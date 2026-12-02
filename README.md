# A second-order work bound for exact DFT

[Submission.lean](Submission.lean) exports `Race.bound` for the exact scalar and index RAM model. One fixed planner and solver compute the exact DFT at every positive transform length. With $t=\log\log n$, the asymptotic upper bound is

$$
n\sqrt{\log n}\exp\left(2\sqrt{\log 3}(\sqrt{3}+\sqrt{2})\sqrt{t}
+\frac{5}{8\log(3/2)}(\log t)^2+O(\log t)\right).
$$

The Lean statement retains the all-length compiler's shift by $\log 11$ and factor $t^2$. Both contribute within the displayed $O(\log t)$ exponent term. [The proof note](note/critical-bound.pdf) derives the estimate. [CriticalDFT.lean](Submission/CriticalDFT.lean) also proves that the work envelope is little-o of every bound with a fixed coefficient above the limit, including the [December 2 verified coefficient](https://bigospeedrun.com/receipts/direct-issue-239-46906641031-1).

Build with `lake build` using the pinned Lean 4.34.1 toolchain and Lake manifest. To audit the principal theorem after building the dependencies, run `lake env lean -DautoImplicit=false Submission.lean`. The required axioms are `propext`, `Classical.choice` and `Quot.sound`.

The proof refines the analysis of [Joseph Bebel's construction](https://github.com/josephbebel/exact-dft-quantitative-proof/tree/43b584ea43e167c965f0c842eafaad9c66f901fe) with OpenAI Codex assistance. The program draws on OpenAI's binary Walsh template and RAM model and reduction, Vladislav Kuznetsov's compiler from verifier PRs 222 and 223, and Gigabyte0x1337's rate-to-DFT wrapper from verifier PR 220. See [the historical notices](Submission/LegacyCredits.lean) and [license](LICENSE).
