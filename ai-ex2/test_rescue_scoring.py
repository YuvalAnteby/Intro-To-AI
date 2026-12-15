"""Fixed-route cases for the recovery probabilities and RESET decisions in the controller proof."""

import unittest
from unittest.mock import patch

from ex2 import Controller, _Plan, _goal_terms
from ext_logistics import Game


def make_controller(horizon, roads, trucks, packages, bonus=0, ferry=False):
    """Trucks have (start, success, death). Packages have (pickup, destination, reward)."""
    game = Game.from_problem({
        "Locations": 1 + max(max(edge) for edge in roads),
        "Roads": roads,
        "Ports": [0, 1] if ferry else [],
        "Ferries": {30: (0, [0, 1], 1)} if ferry else {},
        "ferry_success_prob": {30: 1} if ferry else {},
        "Trucks": {10 + i: (loc, 1) for i, (loc, _, _) in enumerate(trucks)},
        "truck_success_prob": {10 + i: s for i, (_, s, _) in enumerate(trucks)},
        "truck_death_prob": {10 + i: d for i, (_, _, d) in enumerate(trucks)},
        "Packages": {20 + i: (a, b, 1) for i, (a, b, _) in enumerate(packages)},
        "packages_reward": {20 + i: [r] for i, (_, _, r) in enumerate(packages)},
        "goal_reward": bonus,
        "horizon": horizon,
    })
    # Supply explicit candidates. Search deadlines and seeds cannot affect the scores.
    with patch.object(Controller, "_prepare", return_value=None):
        return Controller(game)


def route(controller, *macros):
    model = controller.m
    return _Plan(model.expand(controller.K0, macros, controller.K0), model)


class RescueScoringTests(unittest.TestCase):
    def test_late_rescues_cannot_fund_another_delivery(self):
        c = make_controller(11, [(0, 1), (2, 3), (3, 4)],
                            [(0, 1, 0), (2, 1, 0.5), (2, 1, 0.5)],
                            [(0, 1, 40), (2, 4, 1)], bonus=59)
        plan = route(c, ("L", 0, 0), ("D", 0, 1), ("U", 0, 0),
                     ("L", 1, 1), ("D", 1, 4), ("U", 1, 1))
        c.cands = [plan]
        c._compute_V0()
        finish = plan.law(0, 11)[1][-1][-1]
        bonus, future = _goal_terms(59, finish, 11, c.V0)
        self.assertAlmostEqual(bonus, 59 * 7 / 16)
        self.assertAlmostEqual(future, 40 / 4)
        self.assertEqual(c._eval(plan, 0, 11), (80, 1))
        self.assertEqual(c._eval(plan, 3, 8), (40, 0))

    def test_rescue_beats_the_nominal_deadline_with_either_cache_state(self):
        c = make_controller(6, [(i, i + 1) for i in range(4)],
                            [(0, 1, 1 / 8), (3, 1 / 4, 0)], [(3, 4, 512)])
        for cached in (False, True):
            with self.subTest(cached=cached):
                plan = route(c, ("D", 0, 3), ("L", 0, 0), ("D", 0, 4), ("U", 0, 0))
                if cached:
                    c._law(plan, 0, 6)
                score, count = c._eval(plan, 0, 4)
                self.assertAlmostEqual(score, 512 * (1 / 8) * (1 / 4) ** 3)
                self.assertEqual(count, 1)
                self.assertEqual(c._eval(plan, 0, 3), (0, 0))

    def test_rare_fast_rescue_survives_combination_with_slow_backup(self):
        c = make_controller(34, [(i, i + 1) for i in range(30)],
                            [(0, 1, 1 - 2**-45), (0, 2**-39, 0), (1, 1, 1 - 2**-36)],
                            [(0, 30, 2**1089)])
        plan = route(c, ("L", 0, 0), ("D", 0, 30), ("U", 0, 0))
        score, count = c._eval(plan, 0, 34)
        self.assertEqual(count, 1)
        self.assertAlmostEqual(score / c.m.unit, 1 - 2**-45, places=10)

    def test_earlier_rescue_step_needs_the_whole_survival_prefix(self):
        c = make_controller(13, [(1, 2), (3, 4)],
                            [(0, 1, 0.5), (1, 1, 0), (3, 1, 0.5), (3, 1, 0)],
                            [(0, 2, 0), (3, 4, 8)], ferry=True)
        plan = route(c, ("L", 0, 0), ("B", 0, 0), ("S", 0, 1), ("E", 0, 0),
                     ("D", 0, 2), ("U", 0, 0), ("L", 1, 2), ("D", 2, 4), ("U", 1, 2))
        # BOARD cannot trigger rescue. The following DRIVE can. Both enter the prefix.
        self.assertAlmostEqual(c._eval(plan, 0, 13)[0], 8 * (0.5 + 0.5**3))

    def test_idle_rescuer_stays_in_place_when_the_nominal_goal_is_missed(self):
        c = make_controller(12, [(0, 1), (1, 2), (3, 4)],
                            [(0, 1, 0), (1, 1, 0.5), (3, 1, 0)],
                            [(0, 1, 0), (1, 2, 8), (3, 4, 0)], bonus=4)
        plan = route(c, ("L", 0, 0), ("D", 0, 1), ("U", 0, 0),
                     ("L", 1, 1), ("D", 1, 2), ("U", 1, 1),
                     ("L", 2, 2), ("D", 2, 4), ("U", 2, 2))
        # Truck 0 waits at 1. Starting from its initial location 0 would cost an extra turn.
        self.assertAlmostEqual(c._eval(plan, 0, 12)[0], 12)


if __name__ == "__main__":
    unittest.main()
