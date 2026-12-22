#!/usr/bin/env python3
"""Tests of the import-layer check and of the import-header reader."""

from __future__ import annotations

import unittest

import check_import_layers as layers
from lean_import_syntax import read_header


class HeaderTests(unittest.TestCase):
    def test_modifiers_comments_and_escaped_names(self) -> None:
        source = (
            "/- a /- nested -/ import No.A -/ module -- import No.B\n"
            "public\n import\nA.«B».C import/- c -/A.D\nmeta import all A.E"
        )
        self.assertEqual(read_header(source), (("A.B.C", "A.D", "A.E"), ""))

    def test_the_header_ends_at_the_first_other_command(self) -> None:
        for body in ('def t := "\nimport A.B\n"', "public section", "/-! doc -/ open A\nimport A.B"):
            with self.subTest(body=body):
                imports, rest = read_header("import A.A\n" + body)
                self.assertEqual(imports, ("A.A",))
                self.assertTrue(rest)

    def test_invalid_names_and_unterminated_comments(self) -> None:
        self.assertEqual(read_header("import A.0Invalid\n")[0], ())
        with self.assertRaises(ValueError):
            read_header("import A.B\n/- open")


class ImportLayerPolicyTests(unittest.TestCase):
    def test_layers_are_assigned_from_the_bottom_up(self) -> None:
        self.assertEqual(layers.layer_of("QICLean.Circuit.Gate.FinKronecker"), "gate")
        self.assertEqual(layers.layer_of("QICLean.ManyBody.Sites.Placement.Basic"), "sites")
        self.assertEqual(layers.layer_of("QICLean.ManyBody.Sites.PlacementNorm"), "sites")
        self.assertEqual(layers.layer_of("QICLean.ManyBody.Dynamics.Volterra"), "dynamics")
        self.assertEqual(layers.layer_of("QICLean.Circuit.LocalCircuit"), "circuit")
        self.assertEqual(layers.layer_of("QICLean.Circuit.Party.PartyWord"), "party")
        self.assertEqual(layers.layer_of("QICLean.ManyBody.Hamiltonian.Basic"), "hamiltonian")
        self.assertEqual(layers.layer_of("QICLean.ManyBody.Entropy.Cut.RegionSplit"),
                         "manybody_entropy")
        self.assertEqual(layers.layer_of("QICLean.Entropy.Defs"), "entropy")
        self.assertEqual(layers.layer_of("QICLean.Spectral.Gap.GlobalGap"), "spectral")
        self.assertIsNone(layers.layer_of("QICLean.Topology.Defs"))
        self.assertIsNone(layers.layer_of("QICLean"))

    def test_single_system_layers_form_a_chain(self) -> None:
        chain = ["Algebra", "Analysis", "Spectral", "Channel", "Kraus", "Entropy", "Probability",
                 "Representation"]
        for low, high in zip(chain, chain[1:]):
            with self.subTest(low=low, high=high):
                sources = {
                    f"QICLean.{high}.A": f"import QICLean.{low}.B\ndef a := 0\n",
                    f"QICLean.{low}.B": f"import QICLean.{high}.C\ndef b := 0\n",
                    f"QICLean.{high}.C": "def c := 0\n",
                }
                self.assertEqual(layers.violations(sources),
                                 {f"QICLean.{low}.B -> QICLean.{high}.C"})

    def test_many_body_layers_take_single_systems_not_the_reverse(self) -> None:
        allowed = [("ManyBody.Sites", "Entropy"), ("ManyBody.Entropy", "Entropy"),
                   ("ManyBody.Entropy", "ManyBody.Hamiltonian"),
                   ("ManyBody.Subspace", "Probability"), ("ManyBody.Subspace", "ManyBody.Entropy"),
                   ("ManyBody.Replica", "Representation"), ("ManyBody.Replica", "ManyBody.Entropy")]
        forbidden = [("Entropy", "ManyBody.Sites"), ("Representation", "ManyBody.Replica"),
                     ("ManyBody.Sites", "Representation"), ("ManyBody.Sites", "Probability"),
                     ("ManyBody.Hamiltonian", "ManyBody.Entropy"),
                     ("ManyBody.Subspace", "ManyBody.Replica"),
                     ("ManyBody.Replica", "ManyBody.Subspace"), ("Circuit", "Entropy"),
                     ("Circuit.Gate", "Kraus")]
        for source, target, expected in ([(s, t, False) for s, t in allowed] +
                                         [(s, t, True) for s, t in forbidden]):
            with self.subTest(source=source, target=target):
                sources = {f"QICLean.{source}.A": f"import QICLean.{target}.B\ndef a := 0\n"}
                self.assertEqual(bool(layers.violations(sources)), expected)

    def test_simulation_owns_only_its_specific_prefix(self) -> None:
        self.assertEqual(layers.layer_of("QICLean.Circuit.Simulation.TruncatedProductFormula"),
                         "simulation")
        self.assertEqual(layers.layer_of("QICLean.Circuit.Core.Circuit"), "circuit")
        self.assertEqual(layers.layer_of("QICLean.Circuit.SimulationLike"), "circuit")

    def test_simulation_may_consume_circuits_and_many_body_layers(self) -> None:
        imports = ["QICLean.Algebra.Matrix.MatrixAux", "QICLean.Channel.Basic",
                   "QICLean.ManyBody.Sites.Placement.Basic", "QICLean.Circuit.Gate.Basic",
                   "QICLean.Circuit.ProductFormula", "QICLean.ManyBody.Dynamics.TruncatedEvolution",
                   "QICLean.ManyBody.Hamiltonian.Basic"]
        sources = {"QICLean.Circuit.Simulation.TruncatedProductFormula":
                   "".join(f"import {module}\n" for module in imports) + "def simulation := 0\n"}
        self.assertEqual(layers.violations(sources), set())

    def test_simulation_is_not_a_reverse_import_route(self) -> None:
        target = "QICLean.Circuit.Simulation.TruncatedProductFormula"
        for importer in ["QICLean.Circuit.Core.Circuit", "QICLean.Circuit.ProductFormula",
                         "QICLean.Circuit.Algorithm.QFT", "QICLean.Circuit.Party.Basic",
                         "QICLean.Circuit.Gate.Basic", "QICLean.ManyBody.Sites.Placement.Basic",
                         "QICLean.ManyBody.Dynamics.HeisenbergEvolution",
                         "QICLean.ManyBody.Hamiltonian.Basic"]:
            for via in [target, "QICLean.Circuit.Simulation", "QICLean.Circuit"]:
                with self.subTest(importer=importer, via=via):
                    sources = {
                        target: "def simulation := 0\n",
                        "QICLean.Circuit.Simulation": f"import {target}\n",
                        "QICLean.Circuit": "import QICLean.Circuit.Simulation\n",
                        importer: f"import {via}\ndef consumer := 0\n",
                    }
                    self.assertEqual(layers.violations(sources), {f"{importer} -> {target}"})

    def test_simulation_does_not_widen_other_circuit_layers(self) -> None:
        for importer in ["QICLean.Circuit.Core.Circuit", "QICLean.Circuit.ProductFormula",
                         "QICLean.Circuit.Algorithm.QFT", "QICLean.Circuit.Party.Basic"]:
            for target in ["QICLean.ManyBody.Dynamics.HeisenbergEvolution",
                           "QICLean.ManyBody.Hamiltonian.Basic"]:
                with self.subTest(importer=importer, target=target):
                    sources = {importer: f"import {target}\ndef consumer := 0\n"}
                    self.assertEqual(layers.violations(sources), {f"{importer} -> {target}"})
        importer = "QICLean.Circuit.Simulation.TruncatedProductFormula"
        for target in ["QICLean.Circuit.Algorithm.QFT", "QICLean.Circuit.Party.Basic",
                       "QICLean.Circuit.Model.Protocol", "QICLean.Circuit.Compile.Encoding",
                       "QICLean.Circuit.Protocol.Example", "QICLean.Entropy.Defs"]:
            with self.subTest(target=target):
                self.assertEqual(layers.violations({importer: f"import {target}\ndef sim := 0\n"}),
                                 {f"{importer} -> {target}"})

    def test_model_compile_protocol_own_only_their_specific_prefixes(self) -> None:
        for module, layer in [("QICLean.Circuit.Model.Protocol", "model"),
                              ("QICLean.Circuit.Compile.Encoding", "compile"),
                              ("QICLean.Circuit.Protocol.Example", "protocol"),
                              ("QICLean.Circuit.ModelLike", "circuit"),
                              ("QICLean.Circuit.CompileLike", "circuit"),
                              ("QICLean.Circuit.ProtocolLike", "circuit")]:
            with self.subTest(module=module):
                self.assertEqual(layers.layer_of(module), layer)

    def test_model_compile_protocol_may_consume_lower_layers_in_order(self) -> None:
        lower = ["QICLean.Algebra.Matrix.MatrixAux", "QICLean.Channel.Basic",
                 "QICLean.ManyBody.Sites.Placement.Basic", "QICLean.Circuit.Gate.Basic",
                 "QICLean.Circuit.Core.Circuit"]
        for importer, extra in [
                ("QICLean.Circuit.Model.Protocol", []),
                ("QICLean.Circuit.Compile.Encoding", ["QICLean.Circuit.Model.Protocol"]),
                ("QICLean.Circuit.Protocol.Example",
                 ["QICLean.Circuit.Model.Protocol", "QICLean.Circuit.Compile.Encoding"])]:
            with self.subTest(importer=importer):
                sources = {importer: "".join(f"import {module}\n" for module in lower + extra)
                           + "def p := 0\n"}
                self.assertEqual(layers.violations(sources), set())

    def test_model_compile_protocol_are_not_reverse_import_routes(self) -> None:
        lower = ["QICLean.Circuit.Core.Circuit", "QICLean.Circuit.ProductFormula",
                 "QICLean.Circuit.Algorithm.QFT", "QICLean.Circuit.Party.Basic",
                 "QICLean.Circuit.Gate.Basic", "QICLean.ManyBody.Sites.Placement.Basic",
                 "QICLean.ManyBody.Dynamics.HeisenbergEvolution",
                 "QICLean.ManyBody.Hamiltonian.Basic",
                 "QICLean.Circuit.Simulation.TruncatedProductFormula"]
        for target, prefix, above in [
                ("QICLean.Circuit.Model.Protocol", "QICLean.Circuit.Model", []),
                ("QICLean.Circuit.Compile.Encoding", "QICLean.Circuit.Compile",
                 ["QICLean.Circuit.Model.Protocol"]),
                ("QICLean.Circuit.Protocol.Example", "QICLean.Circuit.Protocol",
                 ["QICLean.Circuit.Model.Protocol", "QICLean.Circuit.Compile.Encoding"])]:
            for importer in lower + above:
                for via in [target, prefix, "QICLean.Circuit"]:
                    with self.subTest(importer=importer, via=via):
                        sources = {
                            target: "def t := 0\n",
                            prefix: f"import {target}\n",
                            "QICLean.Circuit": f"import {prefix}\n",
                            importer: f"import {via}\ndef consumer := 0\n",
                        }
                        self.assertEqual(layers.violations(sources),
                                         {f"{importer} -> {target}"})

    def test_model_compile_protocol_do_not_reach_sideways(self) -> None:
        for importer in ["QICLean.Circuit.Model.Protocol", "QICLean.Circuit.Compile.Encoding",
                         "QICLean.Circuit.Protocol.Example"]:
            for target in ["QICLean.ManyBody.Dynamics.HeisenbergEvolution",
                           "QICLean.ManyBody.Hamiltonian.Basic", "QICLean.Circuit.Algorithm.QFT",
                           "QICLean.Circuit.Party.Basic",
                           "QICLean.Circuit.Simulation.TruncatedProductFormula",
                           "QICLean.Entropy.Defs"]:
                with self.subTest(importer=importer, target=target):
                    self.assertEqual(
                        layers.violations({importer: f"import {target}\ndef p := 0\n"}),
                        {f"{importer} -> {target}"})

    def test_upward_and_sideways_imports_are_violations(self) -> None:
        sources = {
            "QICLean.Circuit.Gate.A": "import QICLean.ManyBody.Sites.Placement.Basic\ntheorem a : True := trivial\n",
            "QICLean.ManyBody.Sites.Placement.Basic": "import QICLean.Circuit.Gate.A\ndef e := 0\n",
            "QICLean.Circuit.LocalCircuit": (
                "import QICLean.ManyBody.Sites.Placement.Basic\nimport QICLean.ManyBody.Hamiltonian.Basic\n"
                "def c := 0\n"
            ),
            "QICLean.ManyBody.Hamiltonian.Basic": (
                "import QICLean.Representation.Defs\ndef h := 0\n"
            ),
            "QICLean.Representation.Defs": (
                "import QICLean.ManyBody.Hamiltonian.Basic\ndef t := 0\n"
            ),
        }
        self.assertEqual(
            layers.violations(sources),
            {
                "QICLean.Circuit.Gate.A -> QICLean.ManyBody.Sites.Placement.Basic",
                "QICLean.ManyBody.Sites.Placement.Basic -> QICLean.Circuit.Gate.A",
                "QICLean.Circuit.LocalCircuit -> QICLean.ManyBody.Hamiltonian.Basic",
                "QICLean.ManyBody.Hamiltonian.Basic -> QICLean.Representation.Defs",
                "QICLean.Representation.Defs -> QICLean.ManyBody.Hamiltonian.Basic",
            },
        )

    def test_import_only_aggregators_are_exempt(self) -> None:
        sources = {
            "QICLean.ManyBody.Hamiltonian": "/- generated -/\nimport QICLean.Circuit.Party\n",
            "QICLean.Circuit.Party": "import QICLean.Circuit.Party.PartyWord\n",
        }
        self.assertEqual(layers.violations(sources), set())

    def test_comments_do_not_hide_or_create_imports(self) -> None:
        sources = {
            "QICLean.Circuit.Gate.Hidden": (
                "import QICLean.Entropy.Defs -- tensor definition\ntheorem a : True := trivial\n"
            ),
            "QICLean.Circuit.Gate.Commented": (
                "/- import QICLean.Entropy.Defs\n  /- nested -/ import QICLean.Representation.Defs -/\n"
                "-- import QICLean.Circuit.LocalCircuit\n"
                "theorem b : True := trivial\n"
            ),
        }
        self.assertEqual(
            layers.violations(sources), {"QICLean.Circuit.Gate.Hidden -> QICLean.Entropy.Defs"}
        )

    def test_import_modifiers_are_recognized(self) -> None:
        sources = {
            "QICLean.Circuit.Gate.A": "public import QICLean.Entropy.Defs\ndef a := 0\n",
            "QICLean.Circuit.Gate.B": "public meta import QICLean.Representation.Defs\ndef b := 0\n",
            "QICLean.Circuit.Gate.C": "import all QICLean.Probability.LocalAlgebra\ndef c := 0\n",
        }
        self.assertEqual(
            layers.violations(sources),
            {
                "QICLean.Circuit.Gate.A -> QICLean.Entropy.Defs",
                "QICLean.Circuit.Gate.B -> QICLean.Representation.Defs",
                "QICLean.Circuit.Gate.C -> QICLean.Probability.LocalAlgebra",
            },
        )

    def test_imports_are_followed_through_nested_aggregators(self) -> None:
        sources = {
            "QICLean.Circuit.Outer": "import QICLean.Circuit.Inner\n",
            "QICLean.Circuit.Inner": "-- wrapper\nimport QICLean.Entropy.Defs\nimport QICLean.Circuit.Geometry\n",
            "QICLean.Circuit.Geometry": "def g := 0\n",
            "QICLean.Circuit.LocalCircuit": "import QICLean.Circuit.Outer\ndef c := 0\n",
            "QICLean.Entropy.Defs": "def t := 0\n",
        }
        self.assertEqual(
            layers.violations(sources), {"QICLean.Circuit.LocalCircuit -> QICLean.Entropy.Defs"}
        )

    def test_party_layer_may_import_circuits_but_not_hamiltonians(self) -> None:
        sources = {
            "QICLean.Circuit.Party.Example": (
                "import QICLean.Circuit.LocalCircuit\nimport QICLean.ManyBody.Hamiltonian.Basic\n"
                "def p := 0\n"
            ),
        }
        self.assertEqual(
            layers.violations(sources),
            {"QICLean.Circuit.Party.Example -> QICLean.ManyBody.Hamiltonian.Basic"},
        )


class SublayerOrderTests(unittest.TestCase):
    TABLE = {
        "QICLean.Analysis": {"(top)": [], "Real": ["(top)"], "Norm": ["Real"], "Order": ["Real"],
                             "TraceNorm": ["Norm", "Order"]},
        "QICLean.Circuit": {"(top)": ["Core"], "Core": ["Geometry"], "Geometry": []},
    }

    def tables(self):
        return layers.close_sublayers(self.TABLE)

    def test_order_is_closed_transitively(self) -> None:
        closed = self.tables()["QICLean.Analysis"]
        self.assertEqual(closed["TraceNorm"], frozenset({"Norm", "Order", "Real", "(top)"}))
        self.assertEqual(closed["(top)"], frozenset())

    def test_cyclic_or_dangling_order_is_rejected(self) -> None:
        with self.assertRaisesRegex(ValueError, "cycle"):
            layers.close_sublayers({"QICLean.Analysis": {"Norm": ["Order"], "Order": ["Norm"]}})
        with self.assertRaisesRegex(ValueError, "unlisted"):
            layers.close_sublayers({"QICLean.Analysis": {"Norm": ["Real"]}})

    def test_subdirectory_of_a_module(self) -> None:
        prefixes = ["QICLean.Circuit", "QICLean.Circuit.Gate", "QICLean.Analysis"]
        self.assertEqual(layers.sublayer_of("QICLean.Analysis.Norm.OpNorm", prefixes),
                         ("QICLean.Analysis", "Norm"))
        self.assertEqual(layers.sublayer_of("QICLean.Analysis.Norm.Schatten.P", prefixes),
                         ("QICLean.Analysis", "Norm"))
        self.assertEqual(layers.sublayer_of("QICLean.Analysis.Defs", prefixes),
                         ("QICLean.Analysis", "(top)"))
        self.assertEqual(layers.sublayer_of("QICLean.Circuit.Gate.Basic", prefixes),
                         ("QICLean.Circuit.Gate", "(top)"))
        self.assertIsNone(layers.sublayer_of("QICLean.Entropy.Defs", prefixes))

    def test_downward_and_transitive_imports_pass(self) -> None:
        sources = {
            "QICLean.Analysis.TraceNorm.A": "import QICLean.Analysis.Real.B\ndef a := 0\n",
            "QICLean.Analysis.Norm.C": "import QICLean.Analysis.Defs\ndef c := 0\n",
            "QICLean.Analysis.Real.B": "def b := 0\n",
            "QICLean.Analysis.Defs": "def d := 0\n",
        }
        self.assertEqual(layers.sublayer_violations(sources, self.tables()), set())

    def test_upward_sideways_and_unlisted_imports_are_violations(self) -> None:
        sources = {
            "QICLean.Analysis.Real.B": "import QICLean.Analysis.Norm.C\ndef b := 0\n",
            "QICLean.Analysis.Norm.C": "import QICLean.Analysis.Order.D\ndef c := 0\n",
            "QICLean.Analysis.Order.D": "import QICLean.Analysis.Parameter.E\ndef d := 0\n",
            "QICLean.Analysis.Defs": "import QICLean.Analysis.Real.B\ndef t := 0\n",
            "QICLean.Analysis.Parameter.E": "def e := 0\n",
        }
        self.assertEqual(layers.sublayer_violations(sources, self.tables()), {
            "QICLean.Analysis.Real.B -> QICLean.Analysis.Norm.C",
            "QICLean.Analysis.Norm.C -> QICLean.Analysis.Order.D",
            "QICLean.Analysis.Order.D -> QICLean.Analysis.Parameter.E",
            "QICLean.Analysis.Defs -> QICLean.Analysis.Real.B",
        })

    def test_imports_across_layers_and_within_a_subdirectory_are_not_checked(self) -> None:
        sources = {
            "QICLean.Circuit.Core.A": "import QICLean.Circuit.Geometry.B\ndef a := 0\n",
            "QICLean.Circuit.Geometry.B": "import QICLean.Analysis.Norm.C\ndef b := 0\n",
            "QICLean.Analysis.Norm.C": "import QICLean.Analysis.Norm.D\ndef c := 0\n",
            "QICLean.Analysis.Norm.D": "def d := 0\n",
        }
        self.assertEqual(layers.sublayer_violations(sources, self.tables()), set())

    def test_aggregators_do_not_hide_imports(self) -> None:
        sources = {
            "QICLean.Analysis.Norm": "import QICLean.Analysis.Norm.C\n",
            "QICLean.Analysis.Norm.C": "def c := 0\n",
            "QICLean.Analysis.Real.B": "import QICLean.Analysis.Norm\ndef b := 0\n",
        }
        self.assertEqual(layers.sublayer_violations(sources, self.tables()),
                         {"QICLean.Analysis.Real.B -> QICLean.Analysis.Norm.C"})

    def test_orders_inside_a_subdirectory_add_to_the_order_of_the_layer(self) -> None:
        inner = layers.close_sublayers(
            {"QICLean.Analysis.Norm": {"Low": [], "High": ["Low"]}})
        sources = {
            "QICLean.Analysis.Norm.Low.A": "import QICLean.Analysis.Norm.High.B\ndef a := 0\n",
            "QICLean.Analysis.Norm.High.B": "import QICLean.Analysis.Norm.Low.C\ndef b := 0\n",
            "QICLean.Analysis.Norm.Low.C": "import QICLean.Analysis.TraceNorm.D\ndef c := 0\n",
            "QICLean.Analysis.TraceNorm.D": "def d := 0\n",
        }
        across = "QICLean.Analysis.Norm.Low.C -> QICLean.Analysis.TraceNorm.D"
        self.assertEqual(layers.sublayer_violations(sources, self.tables(), inner), {
            "QICLean.Analysis.Norm.Low.A -> QICLean.Analysis.Norm.High.B", across})
        self.assertEqual(layers.sublayer_violations(sources, self.tables()), {across})

    def test_repository_inner_orders_refine_a_listed_subdirectory(self) -> None:
        tables = layers.load_sublayers()
        for prefix in layers.load_inner_orders():
            with self.subTest(prefix=prefix):
                owner = layers.sublayer_of(prefix + ".M", tables)
                self.assertIsNotNone(owner)
                self.assertIn(owner[1], tables[owner[0]])
                self.assertEqual(prefix, f"{owner[0]}.{owner[1]}")

    def test_repository_table_is_an_order_of_existing_layers(self) -> None:
        tables = layers.load_sublayers()
        owned = {prefix for _, prefixes in layers.LAYERS for prefix in prefixes}
        for prefix in tables:
            with self.subTest(prefix=prefix):
                self.assertIn(prefix, owned)


class LayerBoundaryTests(unittest.TestCase):

    def test_directory_depth_and_mutual_pair(self):
        self.assertEqual(layers.directory_of('QICLean.ManyBody.Sites.Config'), 'ManyBody/Sites')
        self.assertEqual(layers.directory_of('QICLean.Circuit.Gate.Basic'), 'Circuit/Gate')
        sources = {
            'QICLean.Analysis.A': 'import QICLean.Entropy.B\ndef a := 0\n',
            'QICLean.Entropy.B': 'import QICLean.Analysis.A\ndef b := 0\n',
        }
        pair = 'Analysis <-> Entropy'
        self.assertEqual(set(layers.mutual_directories(sources)), {pair})
        self.assertTrue(any(pair in error for error in layers.policy_errors(sources, {}, {})))

    def test_root_aggregator_cannot_hide_upward_import(self):
        sources = {
            'QICLean': 'import QICLean.Entropy.B\n',
            'QICLean.Circuit.Gate.A': 'import QICLean\ndef a := 0\n',
            'QICLean.Entropy.B': 'def b := 0\n',
        }
        self.assertEqual(layers.violations(sources), {'QICLean.Circuit.Gate.A -> QICLean.Entropy.B'})

    def test_init_is_below_every_layer_and_imported_by_every_root(self):
        sources = {
            'QICLean.Init.Irreducible': 'def i := 0\n',
            'QICLean.Algebra.A': 'import QICLean.Init.Irreducible\ndef a := 0\n',
            'QICLean.Circuit.Gate.B': 'import QICLean.Algebra.A\ndef b := 0\n',
            'QICLean.Entropy.C': 'import Mathlib.Data.Real.Basic\ndef c := 0\n',
        }
        self.assertEqual(layers.violations(sources), set())
        self.assertEqual(layers.missing_init(sources), {'QICLean.Entropy.C'})
        self.assertEqual(layers.violations({
            'QICLean.Init.Bad': 'import QICLean.Algebra.A\ndef i := 0\n',
            'QICLean.Algebra.A': 'def a := 0\n',
        }), {'QICLean.Init.Bad -> QICLean.Algebra.A'})

    def test_every_new_layer_rejects_forbidden_sibling(self):
        for source, target in [('ManyBody.Sites', 'Circuit.Gate'),
                               ('Circuit.Gate', 'Channel'),
                               ('ManyBody.Dynamics', 'ManyBody.Hamiltonian'),
                               ('ManyBody.Hamiltonian', 'Circuit'),
                               ('Circuit', 'ManyBody.Dynamics'),
                               ('Circuit.Party', 'ManyBody.Hamiltonian'),
                               ('Circuit.Model', 'Circuit.Compile'),
                               ('Circuit.Compile', 'Circuit.Protocol'),
                               ('Circuit.Protocol', 'Circuit.Simulation')]:
            with self.subTest(source=source, target=target):
                self.assertTrue(layers.violations({f'QICLean.{source}.A':
                                                  f'import QICLean.{target}.B\ndef a := 0\n'}))


if __name__ == "__main__":
    unittest.main()
