// Search specified neighborhoods of the published dimension-nine snake seeds.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstddef>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
constexpr int cube_size = 512;
constexpr int dimension = 9;
constexpr int target_size = 193;
using Vertices = std::vector<int>;
using Mask = std::bitset<cube_size>;

struct Cube {
    std::array<std::array<int, dimension>, cube_size> neighbors{};
    std::array<Mask, cube_size> closed{};

    Cube() {
        for (int vertex = 0; vertex < cube_size; ++vertex) {
            closed[vertex].set(vertex);
            for (int bit = 0; bit < dimension; ++bit) {
                int neighbor = vertex ^ (1 << bit);
                neighbors[vertex][bit] = neighbor;
                closed[vertex].set(neighbor);
            }
        }
    }

    bool is_path(const Vertices& path) const {
        for (std::size_t i = 0; i < path.size(); ++i) {
            if (path[i] < 0 || path[i] >= cube_size) return false;
            for (std::size_t j = 0; j < i; ++j) {
                if (i == j + 1) {
                    if (path[i] == path[j] || !closed[path[i]][path[j]]) return false;
                } else if (closed[path[i]][path[j]]) {
                    return false;
                }
            }
        }
        return true;
    }
};

class Refill {
public:
    explicit Refill(const Cube& cube) : cube(cube) {}

    Vertices search(const Vertices& path, int left, int right, Mask unavailable) {
        int size = static_cast<int>(path.size());
        // Kept anchors are exempt from the fixed exterior's exclusion mask.
        unavailable.reset(path[left]);
        bool interior = right != size - 1;
        endpoint = interior ? path[right] : -1;
        if (interior) unavailable.reset(endpoint);

        minimum_edges = right - left + target_size - size;
        if (!extend(path[left], unavailable, 0)) return {};
        Vertices result(path.begin(), path.begin() + left);
        result.insert(result.end(), chosen.begin(), chosen.begin() + length);
        result.insert(result.end(), path.begin() + right + 1, path.end());
        return result;
    }

private:
    bool extend(int vertex, const Mask& blocked, int depth) {
        chosen[depth] = vertex;
        if (endpoint == -1 && depth >= minimum_edges) {
            length = depth + 1;
            return true;
        }
        if (endpoint != -1 && !blocked[endpoint] && cube.closed[vertex][endpoint]) {
            // Going anywhere else here would introduce a chord to the endpoint.
            if (depth + 1 < minimum_edges) return false;
            chosen[depth + 1] = endpoint;
            length = depth + 2;
            return true;
        }
        const Mask next_blocked = blocked | cube.closed[vertex];
        for (int next : cube.neighbors[vertex]) {
            if (!blocked[next] && extend(next, next_blocked, depth + 1)) return true;
        }
        return false;
    }

    const Cube& cube;
    std::array<int, cube_size> chosen{};
    int endpoint = -1;
    int length = 0;
    int minimum_edges = 0;
};

struct Tail {
    Vertices vertices;
    Mask occupied;
    Mask closed;
};

class TailCandidates {
public:
    explicit TailCandidates(const Cube& cube) : cube(cube) {}

    std::vector<Tail> enumerate(int anchor, int limit, const Mask& blocked) {
        std::vector<Tail> result;
        Vertices tail;
        extend(anchor, limit, blocked, {}, {}, tail, result);
        return result;
    }

private:
    void extend(int last, int limit, const Mask& blocked, const Mask& occupied,
                const Mask& closed, Vertices& tail, std::vector<Tail>& result) {
        result.push_back({tail, occupied, closed});
        if (static_cast<int>(tail.size()) == limit) return;
        for (int neighbor : cube.neighbors[last]) {
            if (blocked[neighbor] || occupied[neighbor]) continue;
            tail.push_back(neighbor);
            Mask next_occupied = occupied;
            next_occupied.set(neighbor);
            extend(neighbor, limit, blocked | cube.closed[last], next_occupied,
                   closed | cube.closed[neighbor], tail, result);
            tail.pop_back();
        }
    }

    const Cube& cube;
};

Vertices search_windows(const Cube& cube, const std::vector<Vertices>& seeds, int max_width) {
    Refill refill(cube);
    long long cases = 0;
    for (Vertices path : seeds) {
        int size = static_cast<int>(path.size());
        std::vector<Mask> prefix(size + 1);
        std::vector<Mask> suffix(size + 1);
        for (int i = 0; i < size; ++i) prefix[i + 1] = prefix[i] | cube.closed[path[i]];
        for (int i = size - 1; i >= 0; --i) suffix[i] = suffix[i + 1] | cube.closed[path[i]];
        for (int width = 1; width <= max_width; ++width) {
            for (int left = 0; left + width < size; ++left) {
                ++cases;
                int right = left + width;
                auto result = refill.search(path, left, right, prefix[left] | suffix[right + 1]);
                if (!result.empty()) return result;
            }
        }
        std::reverse(path.begin(), path.end());
        for (int width = 1; width <= max_width; ++width) {
            ++cases;
            auto result = refill.search(path, size - 1 - width, size - 1, suffix[width + 1]);
            if (!result.empty()) return result;
        }
    }
    std::cout << "Windows exhausted: " << cases << '\n';
    return {};
}

Vertices search_tails(const Cube& cube, const std::vector<Vertices>& seeds, int max_trim) {
    TailCandidates candidates(cube);
    long long cases = 0;
    long long pairs = 0;
    for (const Vertices& path : seeds) {
        int size = static_cast<int>(path.size());
        for (int left = 1; left <= max_trim; ++left) {
            for (int right = 1; right <= max_trim; ++right) {
                ++cases;
                int end = size - 1 - right;
                int needed = target_size - (end - left + 1);
                Mask bulk;
                for (int i = left + 1; i < end; ++i) bulk |= cube.closed[path[i]];
                auto before = candidates.enumerate(path[left], needed, bulk | cube.closed[path[end]]);
                auto after = candidates.enumerate(path[end], needed, bulk | cube.closed[path[left]]);
                std::sort(after.begin(), after.end(), [](const Tail& a, const Tail& b) {
                    return a.vertices.size() > b.vertices.size();
                });
                for (const Tail& a : before) {
                    for (const Tail& b : after) {
                        if (a.vertices.size() + b.vertices.size() < static_cast<std::size_t>(needed)) {
                            break;
                        }
                        ++pairs;
                        if ((a.occupied & b.closed).any()) continue;
                        Vertices result(a.vertices.rbegin(), a.vertices.rend());
                        result.insert(result.end(), path.begin() + left, path.begin() + end + 1);
                        result.insert(result.end(), b.vertices.begin(), b.vertices.end());
                        return result;
                    }
                }
            }
        }
    }
    std::cout << "Two-tail trim cases exhausted: " << cases << '\n'
              << "Length-eligible two-tail pairs checked: " << pairs << '\n';
    return {};
}
}  // namespace

int main(int argc, char** argv) {
    try {
        if (argc != 2 || (std::string(argv[1]) != "windows" && std::string(argv[1]) != "tails")) {
            throw std::runtime_error("usage: snake_search windows|tails < seeds.txt");
        }
        Cube cube;
        std::vector<Vertices> seeds;
        int count190 = 0;
        int count191 = 0;
        std::string line;
        while (std::getline(std::cin, line)) {
            std::istringstream row(line);
            Vertices path;
            for (int vertex; row >> vertex;) path.push_back(vertex);
            if (!row.eof() || (path.size() != 191 && path.size() != 192) || !cube.is_path(path)) {
                throw std::runtime_error("invalid seed at line " + std::to_string(seeds.size() + 1));
            }
            count190 += path.size() == 191;
            count191 += path.size() == 192;
            seeds.push_back(std::move(path));
        }
        if (count190 != 1042 || count191 != 131) {
            throw std::runtime_error("expected 1,042 length-190 and 131 length-191 seeds");
        }
        std::cout << "Verified seed counts: " << count190 << " at 190 edges and "
                  << count191 << " at 191 edges\n";
        auto result = std::string(argv[1]) == "windows"
                    ? search_windows(cube, seeds, 24)
                    : search_tails(cube, seeds, 12);
        if (result.empty()) {
            std::cout << "No path of at least 192 edges found in these cases.\n";
            return 0;
        }
        if (result.size() < target_size || !cube.is_path(result)) {
            throw std::runtime_error("search produced an invalid witness");
        }
        std::cout << "Witness with " << result.size() - 1 << " edges\n";
        for (int vertex : result) std::cout << vertex << ' ';
        std::cout << '\n';
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
