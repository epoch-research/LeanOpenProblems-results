import Submission.Proof.Work.WCutForest14

/-! # Positive-rank gates with proper-endpoint exits; rank-zero witnesses

A menu is chosen once for each bounded parameter format. `Scene.dispatch` chooses the
active projection itself and calls the before-input polynomial cutter. Label locus and
fixed-witness prices are separate from the cut engine. -/

namespace Erdos1083.WitnessCut14.Forest

open Finset HamCut.Partition PolarForest32 PolarClaims5 MvPolynomial
open scoped Classical

noncomputable section

variable {a b : ℕ} {F : Family a b} {i : F.ι} {G : Strata F} {s : G.Node i}
    {σ : Type*} {D : ℕ} {ε η η₀ : ℝ}

/-- Same-scale fallback lists concatenate without conditions on intersections of labels. -/
def Arms.append (l r : Arms G s D) : Arms G s D where
  n := l.n+r.n
  node := Fin.addCases l.node r.node
  lt := Fin.addCases (fun k ↦ by simpa only [Fin.addCases_left] using l.lt k)
    (fun k ↦ by simpa only [Fin.addCases_right] using r.lt k)
  bound := Fin.addCases (fun k ↦ by simpa only [Fin.addCases_left] using l.bound k)
    (fun k ↦ by simpa only [Fin.addCases_right] using r.bound k)

@[simp] theorem Arms.mass_append (l r : Arms G s D) : (l.append r).mass = l.mass+r.mass := by
  change (∑ k : Fin (l.n+r.n), ((G.edges (Fin.addCases l.node r.node k)).card:ℝ)) = _
  rw [Fin.sum_univ_add]
  simp [mass]

/-- High labels of the two colors can be sent to *distinct* sets of lower nodes. Each
marked occurrence must be actually covered, but its high trace need not be bounded.
Either arm may alternatively be paid from the supplied direct set. -/
theorem routed_of_both {A : Scene F i σ} {Xh : F.Left i → Prop} {Yh : F.Right i → Prop}
    {direct : Finset (F.Pair i)} {l r : Arms G s D}
    (rx : ∀ e ∈ A.E, Xh e.1 → e ∈ direct ∨ ∃ k, e ∈ G.edges (l.node k))
    (ry : ∀ e ∈ A.E, Yh e.2 → e ∈ direct ∨ ∃ k, e ∈ G.edges (r.node k)) :
    Routed A Xh Yh direct (l.append r) := by
  intro e he hh
  rcases hh with hx|hy
  · rcases rx e he hx with hd|⟨k,hk⟩
    · exact Or.inl hd
    · exact Or.inr ⟨Fin.castAdd r.n k, by simpa [Arms.append] using hk⟩
  · rcases ry e he hy with hd|⟨k,hk⟩
    · exact Or.inl hd
    · exact Or.inr ⟨Fin.natAdd l.n k, by simpa [Arms.append] using hk⟩

/-- From ambient low-trace certificates and actual higher-trace fallback routes to a
complete `f480.Cut`. The parent need not know which projection or cut polynomial will
be used. In particular the callback gets the already-proved strict native potential drop. -/
theorem Scene.dispatch [Fintype σ] (A : Scene F i σ) (Xh : F.Left i → Prop) (Yh : F.Right i → Prop)
    {B : Bounds} {m : ℕ} {jx jy Dx Dy : ℕ → ℕ}
    (menu : ∀ z, 0 < z → z ≤ m → Available a b z (jx z) (jy z) (Dx z) (Dy z) ε η₀ B)
    (hR : B.Rmin ≤ F.R i) (hz : 0 < RealRank.dim A.W) (hm : RealRank.dim A.W ≤ m)
    (hx : ∀ u ∈ A.E.image Prod.fst, ¬Xh u → BareRankGlue.WallDep (A.Sx u) (jx (RealRank.dim A.W)) (Dx (RealRank.dim A.W)))
    (hy : ∀ v ∈ A.E.image Prod.snd, ¬Yh v → BareRankGlue.WallDep (A.Sy v) (jy (RealRank.dim A.W)) (Dy (RealRank.dim A.W)))
    (Q : Limits) (ratio : B.ratio ≤ Q.M) (fan : B.fan ≤ Q.strictMax) (l : Arms G s Q.nextFmt)
    (count : l.n+1 ≤ Q.wallMax) (direct : Finset (F.Pair i))
    (bill : (direct.card:ℝ) ≤ Q.A*price a b (F.R i) ε)
    (route : Routed A Xh Yh direct l) {θ : ℝ} (credit : Q.frac ≤ (3/4:ℝ)*θ)
    (seen : θ*(G.edges s).card ≤ A.E.card) (budget : η₀ ≤ Q.frac*η)
    (sink : A.Sink G s (A.low Xh Yh) B.degree Q.nextFmt) : Nonempty (PolarForest32.Cut G ε η Q s) := by
  obtain ⟨J,hJ,hid⟩ := Gate.exists_max_active hz
  change J.card = RealRank.dim A.W at hid
  obtain ⟨hTx,hTy⟩ := A.low_wallDeps Xh Yh J hx hy
  apply A.positive Xh Yh J hJ _ hR hTx hTy Q ratio fan l count direct bill (route.retained credit seen) budget sink
  rw [hid]
  exact menu _ hz hm

/-- A directly priced terminal also works as a node of a common forest. -/
def debit (Q : Limits) (hη : 0 ≤ η) (direct : Finset (F.Pair i))
    (covered : Q.frac*(G.edges s).card ≤ direct.card)
    (bill : (direct.card:ℝ) ≤ Q.A*price a b (F.R i) ε) : PolarForest32.Cut G ε η Q s where
  ns := 0
  strict := Fin.elim0
  ns_le := Nat.zero_le _
  nw := 0
  wall := Fin.elim0
  nw_le := Nat.zero_le _
  lower k := Fin.elim0 k
  format_le k := Fin.elim0 k
  direct := direct
  direct_bill := bill
  cover := by simpa using covered
  packing := by
    simp only [Fintype.sum_empty]
    exact mul_nonneg (mul_nonneg Q.frac_pos.le hη) (show 0 ≤ price a b (F.R i) ε from Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- In particular the input may choose its witness only on `A.E`. Its entire extension
outside that set does not enter the fixed-witness rectangle bill. -/
theorem Scene.finite_bill [DecidableEq (σ → ℝ)] (A : Scene F i σ) {B : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (grid : ∃ S : Finset (σ → ℝ), A.W ⊆ (S : Set (σ → ℝ)) ∧ S.card ≤ B)
    (each : ∀ v ∈ A.E.image A.w, ((A.E.filter fun e ↦ A.w e = v).card : ℝ) ≤ T) :
    (A.E.card:ℝ) ≤ B*T := by
  have hn := (Terminal.counts_of_cover grid (fun e he ↦ (A.valid e he).1)).1
  have split : A.E.card = ∑ v ∈ A.E.image A.w, (A.E.filter fun e ↦ A.w e = v).card :=
    card_eq_sum_card_fiberwise (s := A.E) (t := A.E.image A.w) (f := A.w) (fun _ he ↦ mem_image_of_mem A.w he)
  calc
    (A.E.card:ℝ) = ∑ v ∈ A.E.image A.w, ((A.E.filter fun e ↦ A.w e = v).card:ℝ) := by exact_mod_cast split
    _ ≤ ∑ _v ∈ A.E.image A.w, T := sum_le_sum each
    _ = ((A.E.image A.w).card:ℝ)*T := by simp [nsmul_eq_mul]
    _ ≤ B*T := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hT

/-- The zero-dimensional cut needs only a single polynomial relation per singleton slot
and the genuine fixed-witness price, not an injective witness map or a generic fiber. -/
theorem Scene.zero [Fintype σ] (A : Scene F i σ) (Q : Limits) (hη : 0 ≤ η)
    (h0 : RealRank.dim A.W = 0) {K : Subfield ℝ} {D : ℕ} (hr : FiberRelations K A.W D)
    (covered : Q.frac*(G.edges s).card ≤ A.E.card) {C : ℝ} (hC : 0 ≤ C)
    (each : ∀ v ∈ A.E.image A.w, ((A.E.filter fun e ↦ A.w e=v).card:ℝ) ≤ C*price a b (F.R i) ε)
    (cost : ((D^Fintype.card σ:ℕ):ℝ)*C ≤ Q.A) : Nonempty (PolarForest32.Cut G ε η Q s) := by
  classical
  obtain ⟨T, hT, hB⟩ := Terminal.cover_of_relations (Terminal.relations_of_rank_zero (K := K) h0 hr)
  have hp : 0 ≤ price a b (F.R i) ε := Real.rpow_nonneg (Nat.cast_nonneg _) _
  refine ⟨debit Q hη A.E covered ?_⟩
  calc (A.E.card:ℝ) ≤ ((D^Fintype.card σ : ℕ):ℝ)*(C*price a b (F.R i) ε) :=
        A.finite_bill (mul_nonneg hC hp) ⟨T,hT,hB⟩ each
       _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right cost hp

end
end Erdos1083.WitnessCut14.Forest
