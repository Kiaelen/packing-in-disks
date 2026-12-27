# Verification record

Checked on 27 December 2026 with Lean 4.24.0. The proof projects pin Mathlib commit `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. Public theorem reports were checked for exactly `propext`, `Classical.choice` and `Quot.sound`. There are no admitted cases, project axioms or native evaluation axioms in these proofs.

| Project | Modules | Public axiom checks | Declarations replayed | Record |
| --- | ---: | ---: | ---: | --- |
| Four regular hexagons | 19 | 7 | 264 | [Log](four-hexagons/verification.txt) |
| Five regular hexagons | 26 | 7 | 454 | [Log](five-hexagons/verification.txt) |
| Twelve squares, including variable sides | 69 | 9 | 19,782 | [Log](twelve-squares/verification.txt) |

## What each check means

1. Lake builds each project from Lean source. The mathematical statements have no external certificate hypotheses. Imported declarations from Lean and its libraries are trusted. See the top-level declarations linked from the [release overview](README.md).
2. The checker invokes Lean on the theorem files and parses `#print axioms` for each audited statement. This tests the dependencies of the theorem. Reading the definitions is still essential to assess whether they express the intended mathematics.
3. The optional `Audit.lean` driver uses `Lean.Environment.replay` on local module data with the imported environment. This is a repeated check with the same kernel. Counts include compiler-generated declarations and are per module. Three partial compiler helpers in the square project were skipped by this replay driver. Their names are in the log. The fresh square build covers all 69 modules. The 68 dependencies of the revised `DiskScore` were byte-identical to the previously replayed objects. The new `DiskScore` replay checked all 42 of its declarations. The provided driver runs the whole check in one invocation.
4. The single-file [Arena ports](arena/) use a separate version of Lean and different definitions of packing. Their role is to connect the stated least radii to those exact definitions. A successful local compilation is distinct from a certificate issued by the Arena judge.

## Independent arithmetic checks

Run the following commands from the repository root using Python 3.9+ and its standard library. They require no network access. These implementations and the Lean proofs were developed in the same research project.

    python five-hexagons/checks/check_five.py --all
    python twelve-squares/checks/replay.py
    python twelve-squares/checks/verify.py
    python twelve-squares/checks/circle_score.py
    python twelve-squares/checks/weights.py

The first reconstructs 17 exact Bernstein inequalities for the five-tile proof. For the square estimates, `replay.py` uses directed intervals at scale 10²⁰ and alternating series. A secondary numerical cross-check, `verify.py`, uses a quadtree. It derives absolute error bounds of 1,389 units for the count comparison and 2,133 units per score at scale 10¹⁶. Neither supplies results to Lean. The program `circle_score.py` generates the twelve-square optimum using exact integer geometry in tenths of the radius, validates every vertex and every pair, then prints the center and half-edge representation on a grid of step 10⁻⁹.

The two weight enclosures in Section 3 of the square paper are proved by `wt127_box` and `wt57_box` in [Geometric.lean](twelve-squares/lean/Geometric.lean) using a square-root mesh of 10⁻²⁸. The fixed-point replay returns a slightly wider interval for the weight at radius 1.27. To reproduce both printed bounds directly, [weights.py](twelve-squares/checks/weights.py) solves the two derivative equations with exact rational arithmetic and encloses each square root between consecutive multiples of 10⁻³⁰. It also verifies both reference scores independently using circular segments.

## Reading the papers

The figure in each paper is a schematic drawn from the stated coordinates. Exact constants, bounds and equality conditions are in the text and the Lean source. Each `source.tar.gz` contains only `main.tex` and the figure it uses. Clean-directory builds with pdfLaTeX on TeX Live 2025 reproduced the supplied PDFs byte for byte in our environment with `SOURCE_DATE_EPOCH=1798358400` and `FORCE_SOURCE_DATE=1`. Toolchain and font versions may affect PDF bytes elsewhere.
