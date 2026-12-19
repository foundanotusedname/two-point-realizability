# Reproducing the computations

Use Python 3.10 or later with assertions enabled. Run from the directory containing this file.

~~~sh
python -B replay.py --quick
python -B replay.py --quick --lean
python -B replay.py
~~~

The first command checks the frozen files and archived node arrays, the error estimates, and the finite probability examples. The second also compiles 25 auxiliary statements using Lean 4.19.0 and Lake. The third regenerates the 47,509-node certificate from the 274 integer records. To rebuild the four comparison arrays as well, add the option --rebuild-nodes. A writable copy is required for temporary calculations. Line endings in the frozen files are significant.

The first two appendices of the full paper explain the numerical certificate and the transport argument. Appendix C gives a sufficient perturbation radius. Appendix D describes the scope of the computations. The numerical estimates use exact integer and rational arithmetic. The arguments for stationarity, ergodicity, the infinite random constructions and the three main theorems rely on written proofs.

The A14 archive is retained byte for byte because the independent calculations verify its digest. Its working notes predate the preprint. Use the English manuscripts in the paper directory for the statements and proofs. The public manifest covers the verification inputs, including the subsequent finite checks and the independent programs. Historical drafts and internal assessments are excluded.
