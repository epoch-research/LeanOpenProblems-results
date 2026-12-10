import Submission.RouteGreedy

/-! # Disjoint slices route the entire indexed demand family -/

namespace EG.Routing
noncomputable section
open Finset
variable {V : Type*} [DecidableEq V]

/-- `EG.Router` with a uniform path length bound in edges. -/
def ShortRouter (E : Edges V) (Q : Finset V) (D ℓ : ℕ) : Prop :=
  ∀ (I : Finset ℕ) (a b : ℕ → V), Terminals I a b Q → LoadBound I a b Q D →
    ∃ f, Batch E Q ℓ I a b f

theorem ShortRouter.router {E : Edges V} {Q : Finset V} {D ℓ : ℕ}
    (h : ShortRouter E Q D ℓ) : Router E Q D := by
  intro I a b ht hd
  obtain ⟨f,hf⟩ := h I a b ht hd
  exact ⟨f,fun i hi => (hf.path i hi).1,hf.disj⟩

theorem shortRouter_small (E : Edges V) {Q : Finset V} (D ℓ : ℕ) (hQ : Q.card ≤ 1) :
    ShortRouter E Q D ℓ := by
  intro I a b ht _
  refine ⟨fun i => [a i], ⟨?_,?_⟩⟩
  · intro i hi
    obtain ⟨ha,hb⟩ := ht i hi
    have heq := card_le_one_iff.mp hQ ha hb
    simp [ShortPath,PathIn,pedges,heq,hb]
  · intro i _ j _ _; change Disjoint (pedges [a i]) (pedges [a j]); simp [pedges]

/-- Combine two batches on disjoint demands, using disjoint edge reserves. -/
theorem Batch.glue {E F : Edges V} {Q : Finset V} {ℓ : ℕ} {J K : Finset ℕ}
    {a b : ℕ → V} {f g : ℕ → List V} (p : Batch E Q ℓ J a b f) (q : Batch F Q ℓ K a b g)
    (hJK : Disjoint J K) (hEF : Disjoint E F) : ∃ h, Batch (E ∪ F) Q ℓ (J ∪ K) a b h := by
  have outside {j : ℕ} (hj : j ∈ K) : j ∉ J := fun hh => disjoint_left.mp hJK hh hj
  have cross {i j : ℕ} (hi : i ∈ J) (hj : j ∈ K) : Disjoint (pedges (f i)) (pedges (g j)) :=
    Disjoint.mono (p.path i hi).1.2.2.2.2 (q.path j hj).1.2.2.2.2 hEF
  refine ⟨fun i => if i ∈ J then f i else g i, ⟨?_,?_⟩⟩
  · intro i hi; rcases mem_union.mp hi with hi | hi
    · simpa only [if_pos hi] using (p.path i hi).mono (subset_union_left : E ⊆ E ∪ F) Subset.rfl
    · simpa only [if_neg (outside hi)] using (q.path i hi).mono (subset_union_right : F ⊆ E ∪ F) Subset.rfl
  · intro i hi j hj hij
    change Disjoint (pedges (if i ∈ J then f i else g i)) (pedges (if j ∈ J then f j else g j))
    rcases mem_union.mp hi with hi | hi <;> rcases mem_union.mp hj with hj | hj
    · simpa only [if_pos hi,if_pos hj] using p.disj hi hj hij
    · simpa only [if_pos hi,if_neg (outside hj)] using cross hi hj
    · simpa only [if_neg (outside hi),if_pos hj] using (cross hj hi).symm
    · simpa only [if_neg (outside hi),if_neg (outside hj)] using q.disj hi hj hij

/-- If there are fewer than `2^|H|` pending pairs, greedy halving in the fresh slices
of `H` finishes them. The resulting paths use only edges of those slices. -/
theorem batch_of_slices {ι : Type*} (C : ι → Edges V) {Q : Finset V} {n D : ℕ} {α u : ℝ}
    (hQn : Q.card ≤ n) (hα : 0 < α) (hα1 : α ≤ 1) (hu : 0 < u)
    (hfit : 10 * (lengthBound n α : ℝ) * D ≤ α*u) (hcut : ∀ j, Cut (C j) Q α u)
    (hdis : Pairwise fun i j => Disjoint (C i) (C j)) (a b : ℕ → V) (H : Finset ι) :
    ∀ (I : Finset ℕ), I.card < 2^H.card → Terminals I a b Q → LoadBound I a b Q D →
      ∃ f, Batch (H.biUnion C) Q (lengthBound n α) I a b f := by
  classical
  induction H using Finset.induction_on with
  | empty =>
    intro I hI _ _; simp only [card_empty,pow_zero,Nat.lt_one_iff,card_eq_zero] at hI
    subst I; exact ⟨fun _ => [],.empty ..⟩
  | @insert c H hc ih =>
    intro I hI ht hd
    rw [card_insert_of_notMem hc,pow_succ'] at hI
    obtain ⟨J,hJI,hh,f,hf⟩ := greedy_halving hQn hα hα1 hu (hcut c) hfit ht hd
    obtain ⟨g,hg⟩ := ih (I \ J) (Nat.lt_of_mul_lt_mul_left (hh.trans_lt hI))
      (fun i hi => ht i (mem_sdiff.mp hi).1) (loadBound_subset hd sdiff_subset)
    have hsep : Disjoint (C c) (H.biUnion C) := (disjoint_biUnion_right ..).mpr
      fun j hj => hdis (fun e => hc (e ▸ hj))
    simpa only [biUnion_insert,union_sdiff_of_subset hJI] using hf.glue hg disjoint_sdiff hsep

/-- **Deterministic slice interface.** No coloring assumption, independence, or
`Fintype V` is needed when these slices are supplied. -/
theorem shortRouter_of_slices {E : Edges V} {Q : Finset V} {m n D : ℕ} {α u : ℝ}
    (C : Fin m → Edges V) (hsub : ∀ j, C j ⊆ E) (hdis : Pairwise fun i j => Disjoint (C i) (C j))
    (hcut : ∀ j, Cut (C j) Q α u) (hQn : Q.card ≤ n) (hDn : D ≤ n)
    (hcount : Nat.clog 2 (n^2+1) ≤ m) (hα : 0 < α) (hα1 : α ≤ 1) (hu : 0 < u)
    (hfit : 10 * (lengthBound n α : ℝ) * D ≤ α*u) : ShortRouter E Q D (lengthBound n α) := by
  intro I a b ht hd
  have hI : I.card ≤ n^2 := by
    have h := (twice_card_le ht hd).trans (Nat.mul_le_mul hQn hDn)
    rw [sq]; omega
  have hm := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp hcount
  have hnum : I.card < 2^(univ : Finset (Fin m)).card := by simp only [card_univ,Fintype.card_fin]; omega
  obtain ⟨f,hf⟩ := batch_of_slices C hQn hα hα1 hu hfit hcut hdis a b univ I hnum ht hd
  exact ⟨f,hf.mono_edges (biUnion_subset.mpr fun j _ => hsub j)⟩

end
end EG.Routing
