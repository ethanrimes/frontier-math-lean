// Exhaust orbit occupancy matrices for a free C3 action on a 5-GDD of type 2^15.
// Compile with c++ -std=c++20 -O3 check_order_three.cpp -o /tmp/check_order_three.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <vector>

namespace {
constexpr int zones = 10;
constexpr int all_zones = (1 << zones) - 1;
using Counts = std::array<int, 45>;

// A double column has a specified doubled zone and three singleton zones.
struct Candidate {
    int singles;
    std::array<int, 6> pairs;
};

int population(int mask) { return std::popcount(static_cast<unsigned>(mask)); }
int first_zone(int mask) { return std::countr_zero(static_cast<unsigned>(mask)); }

struct Search {
    int pair_id[zones][zones]{};
    std::array<int, zones> membership{}, mate{}, selected{};
    std::array<int, 4> pure{};
    std::array<std::vector<Candidate>, zones> candidates;
    Counts budget{};
    long long labeled_shapes = 0, canonical_shapes = 0, matching_cases = 0;
    long long nodes = 0, complete = 0;

    Search() {
        int next = 0;
        for (int i = 0; i < zones; ++i)
            for (int j = i+1; j < zones; ++j)
                pair_id[i][j] = pair_id[j][i] = next++;
    }

    bool fits(const Candidate& col, int owner, int remaining) const {
        for (int i = 0; i < 6; ++i)
            if (budget[col.pairs[i]] < (i < 3 ? 2 : 1)) return false;

        for (int used = all_zones ^ remaining; used; used &= used-1) {
            int other = first_zone(used);
            int column_dot = population(col.singles & selected[other]);
            if ((selected[other] >> owner) & 1) column_dot += 2;
            if ((col.singles >> other) & 1) column_dot += 2;
            if (column_dot > 3) return false;
        }
        return true;
    }

    void fill_double_columns(int remaining) {
        ++nodes;
        if (!remaining) {
            assert(std::all_of(budget.begin(), budget.end(), [](int b) { return b == 0; }));
            ++complete;
            return;
        }
        int next_owner = -1;
        std::vector<Candidate> next_choices;
        for (int mask = remaining; mask; mask &= mask-1) {
            int owner = first_zone(mask);
            std::vector<Candidate> choices;
            for (const Candidate& col : candidates[owner])
                if (fits(col, owner, remaining)) choices.push_back(col);
            if (choices.empty()) return;
            if (next_owner < 0 || choices.size() < next_choices.size()) {
                next_owner = owner;
                next_choices.swap(choices);
            }
        }
        for (const Candidate& col : next_choices) {
            for (int k = 0; k < 6; ++k) budget[col.pairs[k]] -= (k < 3 ? 2 : 1);
            selected[next_owner] = col.singles;
            fill_double_columns(remaining ^ (1 << next_owner));
            for (int k = 0; k < 6; ++k) budget[col.pairs[k]] += (k < 3 ? 2 : 1);
        }
    }

    void try_matching() {
        ++matching_cases;
        for (int i = 0; i < zones; ++i) for (int j = i+1; j < zones; ++j) {
            int available = (mate[i] == j ? 2 : 3) - population(membership[i] & membership[j]);
            if (available < 0) return;
            budget[pair_id[i][j]] = available;
        }
        for (int owner = 0; owner < zones; ++owner) {
            auto& options = candidates[owner];
            options.clear();
            for (int x = 0; x < zones; ++x) for (int y = x+1; y < zones; ++y)
                for (int z = y+1; z < zones; ++z) {
                    int singles = (1 << x) | (1 << y) | (1 << z);
                    if ((singles >> owner) & 1) continue;
                    std::array<int, 6> ids = {
                        pair_id[owner][x], pair_id[owner][y], pair_id[owner][z],
                        pair_id[x][y], pair_id[x][z], pair_id[y][z]
                    };
                    Candidate option{singles, ids};
                    if (!fits(option, owner, all_zones)) continue;
                    bool allowed = std::all_of(pure.begin(), pure.end(), [&](int block) {
                        return 2*((block >> owner) & 1) + population(block & singles) <= 3;
                    });
                    if (allowed) options.push_back(option);
                }
            if (options.empty()) return;
        }
        fill_double_columns(all_zones);
    }

    void match_zones(int remaining) {
        if (!remaining) { try_matching(); return; }
        int i = first_zone(remaining);
        int others = remaining ^ (1 << i);
        for (int mask = others; mask; mask &= mask-1) {
            int j = first_zone(mask);
            mate[i] = j;
            mate[j] = i;
            match_zones(others ^ (1 << j));
        }
    }

    void check_shape() {
        pure.fill(0);
        for (int i = 0; i < zones; ++i)
            for (int k = 0; k < 4; ++k)
                if ((membership[i] >> k) & 1) pure[k] |= 1 << i;
        for (int i = 0; i < 4; ++i) {
            if (population(pure[i]) != 5) return;
            for (int j = 0; j < i; ++j)
                if (population(pure[i] & pure[j]) > 3) return;
        }
        ++labeled_shapes;
        std::array<int, 4> order{0, 1, 2, 3};
        while (std::next_permutation(order.begin(), order.end())) {
            std::array<int, zones> image{};
            for (int i = 0; i < zones; ++i)
                for (int j = 0; j < 4; ++j)
                    if ((membership[i] >> order[j]) & 1) image[i] |= 1 << j;
            std::sort(image.begin(), image.end());
            if (image < membership) return;
        }
        ++canonical_shapes;
        match_zones(all_zones);
    }

    void list_shapes(int next, int lower) {
        if (next == zones) { check_shape(); return; }
        for (int pattern = lower; pattern < 16; ++pattern) {
            membership[next] = pattern;
            list_shapes(next+1, pattern);
        }
    }
};
}  // namespace

int main() {
    Search search;
    search.list_shapes(0, 0);
    std::cout << "Pure shapes " << search.labeled_shapes
              << ", canonical " << search.canonical_shapes
              << ", matching cases " << search.matching_cases
              << ", search nodes " << search.nodes
              << ", complete matrices " << search.complete << '\n';
    return !(search.labeled_shapes == 1827 && search.canonical_shapes == 124 &&
             search.matching_cases == 117180 && search.complete == 0);
}
