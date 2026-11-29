// Exhaust the neighborhoods of a labelled 31-block packing on 27 points.
// Usage: check_seed_trades SEED MIN_DELETIONS MAX_DELETIONS
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = std::uint32_t;
using Blocks = std::vector<Mask>;
constexpr int points = 27;
constexpr int seed_size = 31;
constexpr int split = 15;

bool compatible(Mask first, Mask second) {
    return std::popcount(first & second) <= 1;
}

Blocks read_seed(const char* path) {
    std::ifstream file(path);
    Blocks seed;
    for (int row = 0; row < seed_size; ++row) {
        Mask block = 0;
        for (int position = 0; position < 5; ++position) {
            int x;
            if (!(file >> x) || x < 0 || x >= points)
                throw std::runtime_error("Invalid point in seed");
            block |= Mask{1} << x;
        }
        if (std::popcount(block) != 5)
            throw std::runtime_error("Repeated point in seed block");
        for (Mask previous : seed)
            if (!compatible(block, previous))
                throw std::runtime_error("Repeated pair in seed");
        seed.push_back(block);
    }
    file >> std::ws;
    if (!file.eof())
        throw std::runtime_error("Unexpected text after 31 seed blocks");
    return seed;
}

// Every color class is a set of mutually incompatible blocks. A family of
// compatible blocks contains at most one member of each class.
bool colors_allow(const Blocks& blocks, int target) {
    std::vector<Blocks> classes;
    for (Mask block : blocks) {
        auto fits = [block](const Blocks& color) {
            return std::none_of(color.begin(), color.end(),
                                [block](Mask v) { return compatible(block, v); });
        };
        auto color = std::find_if(classes.begin(), classes.end(), fits);
        if (color == classes.end()) {
            classes.push_back({block});
            if (static_cast<int>(classes.size()) == target)
                return true;
        } else {
            color->push_back(block);
        }
    }
    return false;
}

bool find_packing(const Blocks& blocks, int target, Blocks& witness) {
    if (target == 0)
        return true;
    if (static_cast<int>(blocks.size()) < target || !colors_allow(blocks, target))
        return false;
    for (int i = 0; i + target <= static_cast<int>(blocks.size()); ++i) {
        Blocks next;
        for (unsigned j = i + 1; j < blocks.size(); ++j)
            if (compatible(blocks[i], blocks[j]))
                next.push_back(blocks[j]);
        witness.push_back(blocks[i]);
        if (find_packing(next, target - 1, witness))
            return true;
        witness.pop_back();
    }
    return false;
}

template<class Fn>
void subsets(Mask set, Fn visit) {
    for (Mask subset = set;; subset = (subset - 1) & set) {
        visit(subset);
        if (!subset)
            return;
    }
}

struct Candidate {
    Mask block, right_blockers;
};

void print_block(Mask block) {
    for (int i = 0; i < points; ++i)
        if (block & (Mask{1} << i))
            std::cout << i << ' ';
    std::cout << '\n';
}

int main(int argc, char** argv) try {
    if (argc != 4)
        throw std::runtime_error("Expected SEED MIN_DELETIONS MAX_DELETIONS");
    const Blocks seed = read_seed(argv[1]);
    const int first_radius = std::stoi(argv[2]), last_radius = std::stoi(argv[3]);
    if (first_radius < 0 || first_radius > last_radius || last_radius > seed_size)
        throw std::runtime_error("Invalid deletion range");
    const Mask left_limit = Mask{1} << split;
    const Mask right_limit = Mask{1} << (seed_size - split);
    std::vector<std::vector<Candidate>> left_buckets(left_limit);
    int candidate_count = 0;
    for (int a = 0; a < points; ++a)
    for (int b = 0; b < a; ++b)
    for (int c = 0; c < b; ++c)
    for (int d = 0; d < c; ++d)
    for (int e = 0; e < d; ++e) {
        Mask block = (Mask{1} << a) | (Mask{1} << b) | (Mask{1} << c)
                   | (Mask{1} << d) | (Mask{1} << e);
        if (std::find(seed.begin(), seed.end(), block) != seed.end())
            continue;
        Mask blockers = 0;
        for (int i = 0; i < seed_size; ++i)
            if (!compatible(seed[i], block))
                blockers |= Mask{1} << i;
        left_buckets[blockers & (left_limit-1)].push_back({block, blockers >> split});
        ++candidate_count;
    }
    if (candidate_count != 80730 - seed_size)
        throw std::runtime_error("Incorrect candidate count");

    std::array<Blocks, seed_size - split + 1> right_by_size;
    for (Mask right = 0; right < right_limit; ++right)
        right_by_size[std::popcount(right)].push_back(right);
    std::vector<Blocks> right_buckets(right_limit);
    for (int radius = first_radius; radius <= last_radius; ++radius) {
        std::uint64_t neighborhoods = 0;
        for (Mask left = 0; left < left_limit; ++left) {
            int count = radius - std::popcount(left);
            if (count < 0 || count > seed_size - split)
                continue;
            Blocks touched;
            subsets(left, [&](Mask part) {
                for (Candidate c : left_buckets[part]) {
                    if (std::popcount(c.right_blockers) > count)
                        continue;
                    auto& bin = right_buckets[c.right_blockers];
                    if (bin.empty())
                        touched.push_back(c.right_blockers);
                    bin.push_back(c.block);
                }
            });
            for (Mask right : right_by_size[count]) {
                ++neighborhoods;
                Blocks options, witness;
                subsets(right, [&](Mask part) {
                    const auto& bin = right_buckets[part];
                    options.insert(options.end(), bin.begin(), bin.end());
                });
                if (find_packing(options, radius + 1, witness)) {
                    std::cout << "Found a 32-block packing\n";
                    Mask deleted = left | (right << split);
                    for (int i = 0; i < seed_size; ++i)
                        if (!(deleted & (Mask{1} << i)))
                            print_block(seed[i]);
                    for (Mask block : witness)
                        print_block(block);
                    return 0;
                }
            }
            for (Mask part : touched)
                right_buckets[part].clear();
        }
        std::cout << radius << " deletions, " << neighborhoods
                  << " neighborhoods, no extension" << std::endl;
    }
} catch (const std::exception& error) {
    std::cerr << error.what() << '\n';
    return 1;
}
