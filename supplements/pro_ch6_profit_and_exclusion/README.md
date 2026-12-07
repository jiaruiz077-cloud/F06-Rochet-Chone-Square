# F06 research supplement

The PDF contains the argument, references, assumptions, counterexamples and the status of each certificate. It is a separate investigation of the original square manuscript. The LaTeX source is in `tex/`. To rebuild, run `tectonic F06-Profit-and-Exclusion.tex` from that directory, or use a standard LaTeX distribution with XeLaTeX and run twice to resolve references.

The directory `profit_code/` holds the finite menus and dual variables, the certificate verifier, the optional candidate generator, and the equal-bundle profit calculation. Its README gives the exact commands. Python 3.10 or later is sufficient for verification. Only the optional search requires NumPy and SciPy. The file `certificate-replay.txt` contains the output for the reported cases. The rational verifier checks mathematical inequalities on the continuum square. It does not run or depend on a Lean build.

The analytical case distinction, the independent level enclosures, and the optional strengthening that imports the archived Stage 8 hypothesis are distinguished in the paper. A SHA-256 manifest covers the included files.
