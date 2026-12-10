import Submission.BERound
import Submission.BESepSeparator
import Submission.BESplitBanks
import Submission.BECompress
import Submission.EGBankDense
import Submission.EGBackupLedger

/-!
# Uniform cycle decomposition bound

The extraction theorem pays for long cycles and isolates strongly expanding pieces at
a given degree scale. Such pieces are either decomposed directly by the dense theorem,
or used to route the lifting of a decomposition of a smaller graph. The ledger sums
these costs over the successively smaller scales and supports.
-/

namespace Erdos184
open EG
universe u

/-- There is a universal linear bound for the decomposition cost of supported simple graphs. -/
theorem uniform_cycle_bound :
    ∃ C : ℕ, ∀ {V : Type u} [Fintype V] (S : Finset V) (E : Edges V),
      Loopless E → Supported E S → cost E ≤ C * S.card := by
  have hex : ∃ Ta : ℕ, ∀ {V : Type u} [Fintype V], Extracts V Ta := by
    apply BackupExtraction.extracts_of_helpers
    · intro V _ E S k
      exact BagPeel.bag_of_separator BackupExtraction.hasSeparator E S k
    · exact @BackupExtraction.split_banks
  obtain ⟨Ta, ha⟩ := hex
  obtain ⟨Td, hd⟩ := DenseLocal.denseBound.{u}
  exact BackupLedger.linear_of_oracles (Ta := Ta) (Td := Td) (Cd := 48)
    (Cc := max 4 (16 * 48)) (Tc := max 1024 (max Td 1024)) ha hd
    (fun {V} _ => BackupIntegration.compresses (hd (V := V)))
end Erdos184
