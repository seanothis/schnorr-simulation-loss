# Exact finite checks

From the repository root, with Python 3.11 or later and assertions enabled, run

```sh
python3 checks/run.py
```

The driver runs the eleven scripts in separate processes, exits on the first failure and finishes a successful run with `PASS. All 11 finite diagnostics completed.` All calculations use integers or rational numbers. The scripts need only the standard library, run offline and require no Lean installation.

For a quick first check, run `python3 checks/check_table.py`. It reads [the paper source](../paper/main.tex), compares the four rows of Table 1 with the expected decimals and recomputes all 40 entries. In row 3 it obtains simulated success $47/125$ for the proposed mixture, the earlier-position score $11/2500$ and the finite-alphabet lower bound $1/125$. The attainment proof is in [TableMinima.lean](../lean/TableMinima.lean).

## What each calculation tests

| Script | Method and scope |
|---|---|
| [check_table.py](check_table.py) | One-mark recurrence, supporting lines, mixture coordinates and the printed table values. |
| [check_examples.py](check_examples.py) | Compare loss recurrences with exact occupancy counts, including the zero-hash boundary and strictness in (11)–(12). |
| [check_scalars.py](check_scalars.py) | Enumerate 360,372 signing tapes to check (14)–(15). Compare one-hash scores near both cutoffs in (23). |
| [controls.py](controls.py) | Compress observable states to untouched, marked or signed addresses. Check repeat controls, message restrictions and abstract laws. |
| [independent.py](independent.py) | Optimise 192 small table objectives by backward induction. Cross-check (10) separately by inclusion-exclusion and explicit probability laws. |
| [bellman.py](bellman.py) | Retain individual challenge labels and compare the optimum against full signing tapes in 97 cases. |
| [singleton.py](singleton.py) | Compare the unsigned-slot recursion with the single-message formula (34) at 18 prime orders, signing budgets from 0 to 60 and eight weights. |
| [examples.py](examples.py) | Cross-check the raw scores in Table 1 and the increment from (33) by a grid calculation. |
| [scalars.py](scalars.py) | Compare (20), (27) and (33), then enumerate 2,457 conditional success vectors. |
| [last_lookup.py](last_lookup.py) | Enumerate the final verifier position and pairs of answer labels. Include a control for conditioning on the prefix. |
| [plateau.py](plateau.py) | Check (30)–(31), the maximising integer in (33), two-prefix mixtures and the constant interval of the score. |

Some tests overlap deliberately. For example, enumeration and inclusion-exclusion compute the same probabilities by different methods. Counts across scripts should not be added as independent evidence.

The finite table models assume the correspondence between observable answers and response labels. The conditional vectors need not arise from an actual execution. These diagnostics cannot establish a universal theorem, solver optimality or security for deployed signatures. For the scope of the formal proofs, see the [claim map](../docs/CLAIMS.md).
