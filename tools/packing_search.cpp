#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

using Block = std::array<int, 5>;
using Mask = std::uint64_t;

Mask point(int index) { return Mask{1} << index; }

struct Candidate {
    Block block;
    Mask vertices = 0;
};

class Repair {
public:
    std::vector<Candidate> candidates;
    std::vector<Block> solution;
    int visited = 0;

    void enumerate(int depth, Mask available, Block& block, const std::vector<Mask>& graph) {
        if (depth == 5) {
            Candidate candidate{block};
            for (int vertex : block)
                candidate.vertices |= point(vertex);
            candidates.push_back(candidate);
            return;
        }
        while (std::popcount(available) >= 5 - depth) {
            int vertex = std::countr_zero(available);
            available &= ~point(vertex);
            block[depth] = vertex;
            enumerate(depth + 1, available & graph[vertex], block, graph);
        }
    }

    bool find(const std::vector<int>& remaining, int target, int node_limit) {
        if (target == 0)
            return true;
        if (remaining.size() < static_cast<std::size_t>(target) || ++visited > node_limit)
            return false;

        std::vector<int> next;
        next.reserve(remaining.size());
        for (std::size_t i = 0; i + target <= remaining.size() && visited <= node_limit; ++i) {
            const auto& candidate = candidates[remaining[i]];
            next.clear();
            for (std::size_t j = i + 1; j < remaining.size(); ++j)
                if (std::popcount(candidate.vertices & candidates[remaining[j]].vertices) <= 1)
                    next.push_back(remaining[j]);
            solution.push_back(candidate.block);
            if (find(next, target - 1, node_limit))
                return true;
            solution.pop_back();
        }
        return false;
    }
};

void set_block(std::vector<Mask>& graph, const Block& block, bool add) {
    for (int first : block)
        for (int second : block)
            if (first != second) {
                if (add)
                    graph[first] |= point(second);
                else
                    graph[first] &= ~point(second);
            }
}

std::vector<Block> read_seed(const char* path, int n) {
    std::ifstream file(path);
    if (!file)
        throw std::runtime_error("Could not open seed file");

    std::vector<Block> blocks;
    std::vector<Mask> used(n);
    for (std::string line; std::getline(file, line); ) {
        std::istringstream row(line);
        Block block;
        for (int& v : block)
            if (!(row >> v) || v < 0 || v >= n)
                throw std::runtime_error("Seed rows must contain five in-range integers");
        row >> std::ws;
        if (!row.eof())
            throw std::runtime_error("Extra data on seed row");
        std::sort(block.begin(), block.end());
        if (std::adjacent_find(block.begin(), block.end()) != block.end())
            throw std::runtime_error("Seed block contains repeated vertices");
        for (int i = 0; i < 5; ++i)
            for (int j = i + 1; j < 5; ++j)
                if (used[block[i]] & point(block[j]))
                    throw std::runtime_error("Seed repeats a pair");
        set_block(used, block, true);
        blocks.push_back(block);
    }
    if (blocks.empty())
        throw std::runtime_error("Seed is empty");
    return blocks;
}

int main(int argc, char** argv) try {
    if (argc != 7) {
        std::cerr << "Usage: packing_search N SEED TRIALS MIN_REMOVE MAX_REMOVE RNG_SEED\n";
        return 2;
    }

    const int n = std::stoi(argv[1]);
    const int trials = std::stoi(argv[3]);
    const int min_remove = std::stoi(argv[4]);
    const int max_remove = std::stoi(argv[5]);
    if (n < 5 || n > 63 || trials < 1 || min_remove < 1 || min_remove > max_remove)
        throw std::runtime_error("Invalid search parameters");

    auto blocks = read_seed(argv[2], n);
    if (max_remove > static_cast<int>(blocks.size()))
        throw std::runtime_error("Cannot remove more blocks than the seed contains");

    std::mt19937_64 rng(std::stoull(argv[6]));
    const Mask vertices = point(n) - 1;
    std::vector<Mask> leave(n, vertices);
    for (int i = 0; i < n; ++i)
        leave[i] &= ~point(i);
    for (const auto& block : blocks)
        set_block(leave, block, false);

    int replacements = 0;
    for (int trial = 0; trial < trials; ++trial) {
        std::shuffle(blocks.begin(), blocks.end(), rng);
        const int remove = std::uniform_int_distribution<int>(min_remove, max_remove)(rng);
        auto available = leave;
        for (int i = 0; i < remove; ++i)
            set_block(available, blocks[i], true);

        Repair repair;
        Block current;
        repair.enumerate(0, vertices, current, available);
        std::shuffle(repair.candidates.begin(), repair.candidates.end(), rng);
        std::vector<int> remaining(repair.candidates.size());
        std::iota(remaining.begin(), remaining.end(), 0);
        constexpr int node_limit = 5000;
        if (repair.find(remaining, remove + 1, node_limit)) {
            std::cerr << "Improved at trial " << trial + 1 << '\n';
            for (int i = remove; i < static_cast<int>(blocks.size()); ++i)
                repair.solution.push_back(blocks[i]);
            for (const auto& block : repair.solution)
                std::cout << block[0] << ' ' << block[1] << ' ' << block[2] << ' '
                          << block[3] << ' ' << block[4] << '\n';
            return 0;
        }

        repair.visited = 0;
        if (repair.find(remaining, remove, node_limit)) {
            ++replacements;
            leave = available;
            for (int i = 0; i < remove; ++i) {
                blocks[i] = repair.solution[i];
                set_block(leave, blocks[i], false);
            }
        }
    }
    std::cerr << "No improvement in " << trials << " trials (" << replacements
              << " successful repairs)\n";
    return 1;
} catch (const std::exception& error) {
    std::cerr << error.what() << '\n';
    return 2;
}
