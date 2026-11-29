#!/usr/bin/env python3
"""Extract and validate the pinned published Q9 input for snake_search.cpp."""

import argparse
import csv
import hashlib
import io
from pathlib import Path
import sys
import tempfile
import urllib.request
import zipfile

COMMIT = "46c765399353a588ea50444a5d6610f53102b1c2"
URL = (
    "https://raw.githubusercontent.com/Math-AI-Caltech/Snake-in-the-Box/"
    f"{COMMIT}/record_snakes.csv.zip"
)
ARCHIVE_SHA256 = "7bd8ca971a52e6534670b6802d885f53bad0c31a6ba7117f2ba84ee458acb58e"
SEEDS_SHA256 = "c0a91a54a1905256c7b30d95d6559f3eba72b78f596810c147a23fc94b2a82be"


def extract(archive: Path) -> bytes:
    with archive.open("rb") as source:
        actual = hashlib.file_digest(source, "sha256").hexdigest()
    if actual != ARCHIVE_SHA256:
        raise ValueError(f"archive SHA-256 mismatch: {actual}")

    seeds = []
    with zipfile.ZipFile(archive) as compressed:
        for name, expected_length, expected_count in (
            ("record_snakes.csv", 191, 131),
            ("snakes_dim9_190.csv", 190, 1042),
        ):
            count = 0
            with compressed.open(name) as raw:
                for row in csv.DictReader(io.TextIOWrapper(raw, encoding="utf-8", newline="")):
                    if row["n"] != "9":
                        break
                    if int(row["length"]) != expected_length:
                        raise ValueError(f"unexpected edge count in {name}: {row['length']}")
                    seeds.append(row["vertices"])
                    count += 1
            if count != expected_count:
                raise ValueError(f"expected {expected_count} Q9 seeds in {name}, got {count}")

    output = ("\n".join(seeds) + "\n").encode("ascii")
    actual = hashlib.sha256(output).hexdigest()
    if actual != SEEDS_SHA256:
        raise ValueError(f"extracted seeds SHA-256 mismatch: {actual}")
    return output


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--archive",
        type=Path,
        help="use a local copy of the pinned archive instead of downloading it",
    )
    args = parser.parse_args()

    if args.archive:
        output = extract(args.archive)
    else:
        with tempfile.TemporaryDirectory(prefix="snake-seeds-") as directory:
            archive = Path(directory) / "record_snakes.csv.zip"
            urllib.request.urlretrieve(URL, archive)
            output = extract(archive)
    sys.stdout.buffer.write(output)


if __name__ == "__main__":
    main()
