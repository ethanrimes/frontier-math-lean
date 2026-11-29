"""Build the inventory from checked-out research catalogs.

Usage: python tools/catalog.py ERDOS_YAML FORMAL_CONJECTURES_DIR EPOCH_RESULTS_DIR
Requires PyYAML. Writes CSV to stdout.
"""
import argparse
import csv
import json
from pathlib import Path
import re
import subprocess
import sys

import yaml


def benchmark_key(name):
    key = name.lower().removeprefix("oeis_").replace(".", "_")
    match = re.fullmatch(r"a?(\d+)_(.*)", key)
    if match:
        return f"{int(match[1])}_{match[2]}"
    return key


def catalog_rows(erdos_file, formal_dir, epoch_dir):
    erdos = yaml.safe_load(erdos_file.read_text())
    statuses = {int(record["number"]): record["informal_status"]["state"] for record in erdos}
    for record in erdos:
        number = record["number"]
        yield "Erdős Problems", number, f"https://www.erdosproblems.com/{number}", statuses[int(number)]

    revision = subprocess.check_output(
        ["git", "-C", str(formal_dir), "rev-parse", "HEAD"], text=True
    ).strip()
    lean_rows = sorted((formal_dir / "FormalConjectures").rglob("*.lean"))
    for file in lean_rows:
        source = file.read_text()
        for match in re.finditer(r"@\[category research open\b", source):
            relative = file.relative_to(formal_dir)
            line = source.count("\n", 0, match.start()) + 1
            url = f"https://github.com/google-deepmind/formal-conjectures/blob/{revision}/{relative}#L{line}"
            yield "Formal Conjectures", f"{relative}:{line}", url, "research open"

    meta = epoch_dir / "metadata"
    benchmark = json.loads((meta / "erdos/conjectures.json").read_text())
    for name, record in benchmark.items():
        status = statuses.get(record["erdos_number"], "not matched")
        yield "FrontierMath Erdős", name, record["url"], status

    oeis = json.loads((meta / "oeis/conjectures.json").read_text())
    solved = set()
    for file in (epoch_dir / "runs").glob("oeis-*/*/scores.json"):
        score = json.loads(file.read_text())
        if score.get("proof_scorer", {}).get("value") == "C":
            solved.add(benchmark_key(file.parent.name))
    for name, record in oeis.items():
        proved = benchmark_key(name) in solved
        status = "successful in at least one published run" if proved else "no matched success in snapshot"
        yield "OEIS Open", name, f"https://oeis.org/{record['oeis_id']}", status


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("erdos", type=Path)
    parser.add_argument("formal", type=Path)
    parser.add_argument("epoch", type=Path)
    args = parser.parse_args()

    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(["source", "id", "url", "status"])
    writer.writerows(catalog_rows(args.erdos, args.formal, args.epoch))


if __name__ == "__main__":
    main()
