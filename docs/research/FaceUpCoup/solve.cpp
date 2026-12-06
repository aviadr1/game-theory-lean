// Face-up, two-player Coup. Compile with c++ -O3 -std=c++17 solve.cpp -o solve.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

using Cards = std::vector<int>; // sorted role indices; multiplicity matters
enum Role { Duke, Assassin, Captain, Ambassador, Contessa };
constexpr int scale = 1000000, coinStates = 13;
struct Bound {
    int lo = 0, hi = scale;
};
Bound best(Bound x, Bound y) { return {std::max(x.lo, y.lo), std::max(x.hi, y.hi)}; }
Bound worst(Bound x, Bound y) { return {std::min(x.lo, y.lo), std::min(x.hi, y.hi)}; }
Bound opposite(Bound x) { return {scale - x.hi, scale - x.lo}; }

struct Deal {
    Cards me, them, dead;
};
using Key = std::array<Cards, 3>;
struct Draw {
    int weight;
    std::vector<int> next;
};
struct Position {
    int swap;
    bool tax, assassinate, steal, aidBlock, killBlock, stealBlock;
    std::vector<int> loss; // next actor's possible hands after losing influence
    std::vector<Draw> draws;
};
int count(const Cards &c, int r) { return std::count(c.begin(), c.end(), r); }
Cards sorted(Cards c) {
    std::sort(c.begin(), c.end());
    return c;
}

struct Game {
    std::map<Key, int> ids;
    std::vector<Deal> deals;
    std::vector<Position> positions;
    std::vector<Cards> hands;
    int id(const Cards &me, const Cards &them, const Cards &dead) const {
        return ids.at({me, them, dead});
    }
    Game() {
        for (int i = 0; i < 5; ++i) {
            hands.push_back({i});
            for (int j = i; j < 5; ++j)
                hands.push_back({i, j});
        }
        auto discards = hands;
        discards.push_back({});
        for (const auto &me : hands)
            for (const auto &them : hands)
                for (const auto &dead : discards) {
                    if (me.size() + them.size() + dead.size() != 4)
                        continue;
                    bool valid = true;
                    for (int r = 0; r < 5; ++r)
                        if (count(me, r) + count(them, r) + count(dead, r) > 3)
                            valid = false;
                    if (valid) {
                        ids.emplace(Key{me, them, dead}, deals.size());
                        deals.push_back({me, them, dead});
                    }
                }
        for (const auto &d : deals)
            positions.push_back(transitions(d));
    }
    Position transitions(const Deal &d) const {
        Position p{};
        p.swap = id(d.them, d.me, d.dead);
        p.tax = count(d.me, Duke);
        p.assassinate = count(d.me, Assassin);
        p.steal = count(d.me, Captain);
        p.aidBlock = count(d.them, Duke);
        p.killBlock = count(d.them, Contessa);
        p.stealBlock = count(d.them, Captain) || count(d.them, Ambassador);
        if (d.them.size() == 2)
            for (int i = 0; i < 2; ++i) {
                auto dead = d.dead;
                dead.push_back(d.them[i]);
                p.loss.push_back(id({d.them[1 - i]}, d.me, sorted(dead)));
            }
        if (!count(d.me, Ambassador))
            return p;
        std::array<int, 5> court{};
        for (int r = 0; r < 5; ++r)
            court[r] = 3 - count(d.me, r) - count(d.them, r) - count(d.dead, r);
        int total = 0;
        for (int r = 0; r < 5; ++r)
            for (int s = r; s < 5; ++s) {
                int w = r == s ? court[r] * (court[r] - 1) / 2 : court[r] * court[s];
                if (!w)
                    continue;
                auto pool = d.me;
                pool.push_back(r);
                pool.push_back(s);
                pool = sorted(pool);
                Draw draw{w, {}};
                for (const auto &h : hands)
                    if (h.size() == d.me.size() &&
                        std::includes(pool.begin(), pool.end(), h.begin(), h.end()))
                        draw.next.push_back(id(d.them, h, d.dead));
                total += w;
                p.draws.push_back(draw);
            }
        assert(total == 55); // two cards from the eleven-card court
        return p;
    }
};
using Coins = std::array<std::array<Bound, coinStates>, coinStates>;
using Table = std::vector<Coins>;
enum Action { Income, Aid, Tax, Steal, Assassinate, Coup, Exchange };
const char *labels[] = {"income", "aid", "tax", "steal", "assassinate", "coup", "exchange"};
template <class Visit>
void actions(const Position &p, int mine, int theirs, const Table &prev, Visit visit) {
    auto pass = [&](int a, int b) { return opposite(prev[p.swap][b][a]); };
    auto hit = [&](int cost) {
        Bound v{scale, scale};
        for (int i : p.loss)
            v = worst(v, opposite(prev[i][theirs][mine - cost]));
        return v;
    };
    if (mine >= 7)
        visit(Coup, hit(7));
    if (mine >= 10)
        return;
    visit(Income, pass(mine + 1, theirs));
    auto blocked = [&](Bound v, bool canBlock, int cost = 0) {
        return canBlock ? worst(v, pass(mine - cost, theirs)) : v;
    };
    visit(Aid, blocked(pass(mine + 2, theirs), p.aidBlock));
    if (p.tax)
        visit(Tax, pass(mine + 3, theirs));
    if (p.steal) {
        int t = std::min(2, theirs);
        visit(Steal, blocked(pass(mine + t, theirs - t), p.stealBlock));
    }
    if (p.assassinate && mine >= 3)
        visit(Assassinate, blocked(hit(3), p.killBlock, 3));
    if (!p.draws.empty()) {
        int lo = 0, hi = 0;
        for (const auto &draw : p.draws) {
            Bound keep{0, 0};
            for (int i : draw.next)
                keep = best(keep, opposite(prev[i][theirs][mine]));
            lo += draw.weight * keep.lo;
            hi += draw.weight * keep.hi;
        }
        visit(Exchange, {lo / 55, (hi + 54) / 55});
    }
}
int multiplicity(const Cards &own, const Cards &rival) {
    int a = 3 - count(own, rival[0]), b = 3 - count(own, rival[1]);
    return rival[0] == rival[1] ? a * (a - 1) / 2 : a * b;
}
std::string name(const Cards &c) {
    const std::string roles[] = {"Duke", "Assassin", "Captain", "Ambassador", "Contessa"};
    std::string result;
    for (int r : c) {
        if (!result.empty())
            result += "+";
        result += roles[r];
    }
    return result;
}

// An interval represents [lo/scale, hi/scale]. Weight distinct physical deals,
// not distinct role pairs. Use 64 bits for the sum over all 8190 labelled deals.
struct Average {
    std::int64_t lo = 0, hi = 0;
    int total = 0;
    void add(Bound value, int weight) {
        lo += std::int64_t(weight) * value.lo;
        hi += std::int64_t(weight) * value.hi;
        total += weight;
    }
    void print() const { std::cout << ',' << lo / total << ',' << (hi + total - 1) / total; }
};

int favorite(Bound value) {
    if (value.lo > scale / 2)
        return 1;
    if (value.hi < scale / 2)
        return -1;
    return 0;
}

void report(const Game &g, const Table &values, int firstCoins, bool showDeals) {
    Average seat;
    int sameHand = 0, firstEitherWay = 0, secondEitherWay = 0, unclassified = 0;
    int forced = 0, interior = 0, unresolved = 0, maxWidth = 0;
    std::cout << "Starting coins (" << firstCoins << ",2)\n"
              << "hand,first_lo,first_hi,second_lo,second_hi (millionths)\n";
    for (const auto &own : g.hands)
        if (own.size() == 2) {
            Average first, second;
            for (const auto &other : g.hands)
                if (other.size() == 2) {
                    int w = multiplicity(own, other);
                    if (!w)
                        continue;
                    Bound v = values[g.id(own, other, {})][firstCoins][2];
                    Bound swapped = values[g.id(other, own, {})][firstCoins][2];
                    first.add(v, w);
                    second.add(opposite(swapped), w);
                    int dealWeight = multiplicity({}, own) * w;
                    seat.add(v, dealWeight);
                    if (favorite(v) * favorite(swapped) == -1)
                        sameHand += dealWeight;
                    else if (favorite(v) == 1 && favorite(swapped) == 1)
                        firstEitherWay += dealWeight;
                    else if (favorite(v) == -1 && favorite(swapped) == -1)
                        secondEitherWay += dealWeight;
                    else
                        unclassified += dealWeight;
                    if (v.lo == scale || v.hi == 0)
                        forced += dealWeight;
                    else if (v.lo > 0 && v.hi < scale)
                        interior += dealWeight;
                    else
                        unresolved += dealWeight;
                    maxWidth = std::max(maxWidth, v.hi - v.lo);
                    if (showDeals) {
                        std::cout << "deal," << firstCoins << ',' << name(own) << ',' << name(other)
                                  << ',' << v.lo << ',' << v.hi;
                        actions(g.positions[g.id(own, other, {})], firstCoins, 2, values,
                                [&](Action a, Bound x) {
                                    std::cout << ',' << labels[a] << '=' << x.lo << ':' << x.hi;
                                });
                        std::cout << '\n';
                    }
                }
            assert(first.total == 78 && second.total == 78);
            std::cout << name(own);
            first.print();
            second.print();
            std::cout << '\n';
        }
    assert(seat.total == 8190);
    std::cout << "first seat";
    seat.print();
    std::cout << "\n";
    std::cout << "same hand favored," << sameHand << "\nfirst seat favored either way,"
              << firstEitherWay << "\nsecond seat favored either way," << secondEitherWay
              << "\nunclassified," << unclassified << "\nforced finite win or loss," << forced
              << "\nstrictly interior," << interior << "\nendpoint unresolved," << unresolved
              << "\nmaximum deal interval width," << maxWidth << "\n";
}
int main(int argc, char **argv) {
    int horizon = argc > 1 ? std::stoi(argv[1]) : 48;
    const bool showDeals = argc == 3 && std::string(argv[2]) == "--deals";
    const bool query = argc == 8 && std::string(argv[2]) == "--position";
    if (horizon < 1 || (argc > 2 && !showDeals && !query))
        throw std::invalid_argument(
            "usage: solve [turns [--deals | --position own rival dead ownCoins rivalCoins]]");
    Game g;
    Table prev(g.deals.size()), next = prev;
    for (int h = 1; h <= horizon; ++h) {
        bool changed = false;
        for (size_t i = 0; i < g.deals.size(); ++i)
            for (int a = 0; a < coinStates; ++a)
                for (int b = 0; b < coinStates; ++b) {
                    Bound v{0, 0};
                    actions(g.positions[i], a, b, prev, [&](Action, Bound x) { v = best(v, x); });
                    // Intersect with the previous certified enclosure to keep all refinements.
                    Bound old = prev[i][a][b];
                    v = {std::max(v.lo, old.lo), std::min(v.hi, old.hi)};
                    assert(v.lo <= v.hi);
                    changed |= v.lo != old.lo || v.hi != old.hi;
                    next[i][a][b] = v;
                }
        prev.swap(next);
        if (!changed)
            break;
    }
    if (query) {
        int mine = std::stoi(argv[6]), theirs = std::stoi(argv[7]);
        if (mine < 0 || theirs < 0 || mine >= coinStates || theirs >= coinStates)
            throw std::invalid_argument("coin balances must be between zero and twelve");
        for (size_t i = 0; i < g.deals.size(); ++i) {
            const Deal &d = g.deals[i];
            if (name(d.me) != argv[3] || name(d.them) != argv[4] ||
                (d.dead.empty() ? "-" : name(d.dead)) != argv[5])
                continue;
            actions(g.positions[i], mine, theirs, prev, [&](Action a, Bound x) {
                std::cout << labels[a] << ',' << x.lo << ',' << x.hi << '\n';
            });
            return 0;
        }
        throw std::invalid_argument(
            "unrecognized deal; use canonical role order and - for no discarded cards");
    }
    for (int firstCoins : {1, 2})
        report(g, prev, firstCoins, showDeals);
}
