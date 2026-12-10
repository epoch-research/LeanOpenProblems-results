import Submission.PDRichWitness

/-! # The heavy-family bound under exclusion of a tagged complete-bipartite witness -/

namespace Erdos571

open PDRich

/-- Any host property ruling out a fixed-size clean tagged biclique has the
uniform finite-family heavy-path bound. The minimum degree assumption in the
interface is not needed. -/
theorem pd_heavy_of_forbid_witness {K L t : ℕ} (ht : 0 < t)
    {ok : ∀ n, SimpleGraph (Fin n) → Prop}
    (noWitness : ∀ {n} {G : SimpleGraph (Fin n)}, ok n G → Witness G L t → False) :
    PDHeavyBound ok K L := by
  intro j hj hjL B M _hB _hM
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hjL
  let k := budget t (j+s)
  let C := charge K M B j
  let b := 2*k*(B*B)*loss C t + (j-1)*k*(B*B)
  refine ⟨b,4*C*t+1,?_⟩
  intro n G _ d hd hok _hmin hmax A hA hB
  by_contra! hbad
  obtain ⟨data⟩ := extract (k := k) hj ht hd (by dsimp [b,C]; omega) hmax hA hB hbad
  obtain ⟨w⟩ := fromCore data hj hA hB (by dsimp [b]; omega) s (le_refl k)
  exact noWitness hok w

end Erdos571
