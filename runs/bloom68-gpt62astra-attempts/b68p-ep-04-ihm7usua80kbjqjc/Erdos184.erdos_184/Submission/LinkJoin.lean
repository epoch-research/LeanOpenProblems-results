import Submission.LinkBudget
import Submission.LinkResidual

/-! Choosing two unused port edges and a short internal connector for one demand. -/

namespace EG.Linking
open SimpleGraph Finset
variable {V : Type*} {G : SimpleGraph V}

/-- In a cluster, discard exactly the vertices whose used internal degree
has reached a quarter of the expansion parameter. Choose both ports outside
this set, then connect them without using any discarded vertex or old edge. -/
theorem connector {C : Finset V} {F : Finset (Sym2 V)} {t u : V} {k w : ℕ}
    (b : Budget k w) (hC : C.card ≤ w) (hexp : Expands G C (k^960))
    (hF : F.card ≤ k^1050 * k^60) (ht : k^930 ≤ degIn G C t) (hu : k^930 ≤ degIn G C u)
    (hdt : inc F t ≤ k^760) (hdu : inc F u ≤ k^760) :
    ∃ p q, G.Adj t p ∧ G.Adj u q ∧ s(t,p) ∉ F ∧ s(u,q) ∉ F ∧
      ∃ m : G.Walk p q, m.IsPath ∧ Clear C F m ∧ m.length + 2 ≤ k^60 := by
  classical
  let E := F.filter fun e => ∀ v ∈ e, v ∈ C
  let d := k^960 / 4
  let Z := C.filter fun v => d ≤ inc E v
  have hZ : Z.card ≤ k^200 := by
    apply b.saturated
    calc
      _ = ∑ _v ∈ Z, d := by simp [d]
      _ ≤ ∑ v ∈ Z, inc E v := sum_le_sum fun v hv => (mem_filter.mp hv).2
      _ ≤ 2 * E.card := sum_inc_le E Z
      _ ≤ _ := Nat.mul_le_mul_left _ ((card_filter_le ..).trans hF)
  have port (v) (hfan : k^930 ≤ degIn G C v) (hload : inc F v ≤ k^760) :
      ∃ p ∈ C \ Z, G.Adj v p ∧ s(v,p) ∉ F := by
    let D := C.filter (G.Adj v)
    obtain ⟨X, hXD, hcount, hclear⟩ := available_neighbors D Z F v
    change k^930 ≤ D.card at hfan
    have hpos : 0 < X.card := by have := b.ports; omega
    obtain ⟨p, hp⟩ := card_pos.mp hpos
    obtain ⟨hpC, hadj⟩ := mem_filter.mp (hXD hp)
    obtain ⟨hpZ, hfree⟩ := hclear p hp
    exact ⟨p, mem_sdiff.mpr ⟨hpC, hpZ⟩, hadj, hfree⟩
  obtain ⟨p, hp, htp, hpt⟩ := port t ht hdt
  obtain ⟨q, hq, huq, hqu⟩ := port u hu hdu
  have hdeg (y) (hy : y ∈ C \ Z) : inc E y ≤ d := by
    by_contra! h
    exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1, h.le⟩)
  have hslack : d + Z.card + d ≤ k^960 :=
    (Nat.add_le_add_right (Nat.add_le_add_left hZ d) d).trans b.slack
  obtain ⟨m, hm, hL, hc⟩ := residual_path hexp hdeg hslack (hC.trans_lt b.volume) hp hq
  have stays (v) (hv : v ∈ m.support) : v ∈ C := (mem_sdiff.mp (hc.stays v hv)).1
  refine ⟨p, q, htp, huq, hpt, hqu, m, hm, ⟨stays, ?_⟩, (Nat.add_le_add_right hL 2).trans b.length⟩
  intro e he heF
  exact hc.free e he (mem_filter.mpr ⟨heF, fun v hv => stays v (Walk.mem_support_of_mem_edges he hv)⟩)

end EG.Linking
