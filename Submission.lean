import Submission.CriticalDFT

/-!
Second-order work analysis of Joseph Bebel's exact DFT construction
(43b584ea43e167c965f0c842eafaad9c66f901fe), with OpenAI Codex assistance.
The underlying construction uses OpenAI's binary Walsh template, scalar and index RAM
and all-length reduction, Vladislav Kuznetsov's RAM compiler (verifier PRs 222 and 223),
and Gigabyte0x1337's rate-to-DFT wrapper (verifier PR 220).
Historical notices are in Submission/LegacyCredits.lean and LICENSE.
-/

open OAI.PowerSaving Filter Asymptotics Real

/-- All-length exact DFT in the existing RAM model, with the explicit second-order
work envelope. The shift by log 11 and the factor t^2 are from the compiler. -/
theorem Race.bound :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ planner solve W, DFTProgram planner solve W ∧
      (fun n : ℕ => (W n : ℝ)) =O[atTop]
        (fun n : ℕ =>
          let t := log (log (n : ℝ))
          let x := log 11 + t
          (n : ℝ) * sqrt (log (n : ℝ)) *
            exp ((2 * sqrt (log 3) * (sqrt 3 + sqrt 2)) * sqrt x +
              ((5 / 4) / (2 * log (3 / 2))) * (log (1 + x))^2 +
              A * log (1 + x)) * t^2) := by
  obtain ⟨planner, solve, W, hprog, hwork, _⟩ := CriticalDFT.all_lengths
  exact ⟨CriticalDFT.linearCoefficient, CriticalDFT.linearCoefficient_nonneg,
    planner, solve, W, hprog, hwork⟩

#print axioms Race.bound
