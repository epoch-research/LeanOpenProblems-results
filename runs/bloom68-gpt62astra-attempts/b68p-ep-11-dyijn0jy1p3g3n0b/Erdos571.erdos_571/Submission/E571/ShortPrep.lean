import Submission.E571.PathLight

/-! Finite long-arm incidence preparation. The scale on the two sides of the
pivot is `D^r` and `D`, where `D` is the maximum degree bound. Density losses
are integer factors, chosen independently of the actual link threshold. -/
noncomputable section
open SimpleGraph Finset Filter Function
open scoped Classical BigOperators Topology
namespace Erdos571.Upper.ShortPrep
open PathTools SponsorCore

variable {V Z : Type*}

theorem max_row (R : V → Z → Prop) (X : Finset V) {W : Finset Z} (hw : W.Nonempty) :
    ∃ b ∈ W, edges R X W ≤ W.card * (X.filter (fun x => R x b)).card := by
  obtain ⟨b,hb,hm⟩ := exists_max_image W (fun b => (X.filter (fun x => R x b)).card) hw
  refine ⟨b,hb,?_⟩
  rw [edges_swap]; simpa [edges] using sum_le_sum (s := W) hm

/-- Delete low-degree points without losing more than half of the scaled edge count. -/
theorem high_points (R : V → Z → Prop) {X : Finset V} {W : Finset Z} {M D C : ℕ}
    (hD : 0 < D) (hX : X.card ≤ M) (hW : W.card ≤ D) (dense : M*D ≤ C * edges R X W) :
    ∃ U ⊆ X, M ≤ (2*C)*U.card ∧ ∀ u ∈ U, D ≤ (2*C)*(W.filter (R u)).card := by
  classical
  let U := X.filter fun u => D ≤ (2*C)*(W.filter (R u)).card
  have hU : U ⊆ X := filter_subset ..
  refine ⟨U,hU,?_,fun u hu => (mem_filter.mp hu).2⟩
  have hp : edges R (X \ U) W + edges R U W = edges R X W := sum_sdiff hU
  have hlo : 2*C*edges R (X \ U) W ≤ M*D := by
    rw [edges,mul_sum]
    calc
      _ ≤ ∑ _ ∈ X \ U, D := sum_le_sum fun u hu => by
        obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hu
        exact le_of_lt (lt_of_not_ge (fun h => h₂ (mem_filter.mpr ⟨h₁,h⟩)))
      _ ≤ M*D := by simpa using Nat.mul_le_mul_right D ((card_le_card sdiff_subset).trans hX)
  have hhi : edges R U W ≤ U.card*D := by
    simpa [edges] using sum_le_sum (s := U) (fun u _ => (card_filter_le W (R u)).trans hW)
  refine Nat.le_of_mul_le_mul_right ?_ hD
  calc
    M*D ≤ 2*C*edges R U W := by nlinarith only [dense,hlo,congrArg (fun n : ℕ => (2*C)*n) hp]
    _ ≤ _ := (Nat.mul_le_mul_left _ hhi).trans_eq (Nat.mul_assoc ..).symm

/-- Choose distinct reserved tags, keeping a *scaled* number of common high
points. The high-degree assumption is on the original pool throughout. -/
theorem reserve (R : V → Z → Prop) (m : ℕ) {M D C N : ℕ} (hd : 0 < D) (hM : 0 < M)
    (big : (2*C)*m ≤ D) {X : Finset V} {W : Finset Z} (hw : W.card ≤ D)
    (hx : M ≤ N*X.card) (high : ∀ x ∈ X, D ≤ C*(W.filter (R x)).card) :
    ∃ T ⊆ W, T.card = m ∧ ∃ U ⊆ X, M ≤ N*(2*C)^m*U.card ∧ ∀ u ∈ U, ∀ b ∈ T, R u b := by
  classical
  induction m with
  | zero => exact ⟨∅,empty_subset _,rfl,X,Subset.rfl,by simpa using hx,by simp⟩
  | succ m ih =>
    obtain ⟨T,hTW,hT,U,hUX,hsize,hUT⟩ := ih ((Nat.mul_le_mul_left _ (Nat.le_succ m)).trans big)
    have deg (x) (hx : x ∈ U) : D ≤ (2*C)*((W \ T).filter (R x)).card := by
      have h₁ := high x (hUX hx)
      have h₂ : ((W \ T).filter (R x)).card + (T.filter (R x)).card = (W.filter (R x)).card := by
        rw [show ((W \ T).filter (R x)) = W.filter (R x) \ T.filter (R x) by ext z; simp; tauto,card_sdiff_add_card_eq_card (filter_subset_filter _ hTW)]
      have h₃ := card_filter_le T (R x)
      rw [hT] at h₃
      have h₄ : (2*C)*m ≤ D := (Nat.mul_le_mul_left _ (Nat.le_succ m)).trans big
      nlinarith only [Nat.mul_le_mul_left (2*C) h₃,h₄,congrArg (fun n : ℕ => 2*C*n) h₂,h₁]
    have hUn : U.Nonempty := card_pos.mp (by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hsize; omega)
    have hn : (W \ T).Nonempty := by
      obtain ⟨x,hx⟩ := hUn
      have h := deg x hx
      by_contra hh; rw [not_nonempty_iff_eq_empty.mp hh] at h; simp at h; omega
    obtain ⟨b,hb,hm⟩ := max_row R U hn
    let U' := U.filter (fun x => R x b)
    have he : U.card*D ≤ (2*C)*edges R U (W \ T) := by
      simpa [edges,mul_sum] using sum_le_sum (s := U) deg
    have h' : U.card ≤ (2*C)*U'.card := by
      refine Nat.le_of_mul_le_mul_right ?_ hd
      calc
        _ ≤ (2*C)*edges R U (W \ T) := he
        _ ≤ (2*C)*((W \ T).card*U'.card) := Nat.mul_le_mul_left _ hm
        _ ≤ (2*C)*(D*U'.card) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans hw))
        _ = _ := by ring
    refine ⟨insert b T,insert_subset (mem_sdiff.mp hb).1 hTW,by simp [(mem_sdiff.mp hb).2,hT],U',
      (filter_subset ..).trans hUX,?_,?_⟩
    · exact hsize.trans ((Nat.mul_le_mul_left _ h').trans_eq (by rw [pow_succ]; ring))
    · intro u hu b' hb'; rcases mem_insert.mp hb' with rfl | hh
      · exact (mem_filter.mp hu).2
      · exact hUT u (mem_filter.mp hu).1 _ hh

variable {β : ℝ} (H : HostSeq β)

/-- All possible far endpoints of an `r`-arm into the pivot (not just the
retained ones). This definition also applies with a passing row as pivot. -/
def points (i r : ℕ) (w : H.V i) : Finset (H.V i) :=
  univ.image (fun f : {f : Path r →g H.G i // f (Fin.last r) = w} => f.val 0)

theorem card_points (i r : ℕ) (w : H.V i) : (points H i r w).card ≤ (H.K*H.d i)^r :=
  card_image_le.trans (by simpa only [card_univ, ← Nat.card_eq_fintype_card] using card_ends H i r w)

/-- Charge a retained path to its pivot, passing pair, and one of `B` arms. -/
theorem pivot_count (i r A B : ℕ) (good : (Fin (r+1) → H.V i) → Prop)
    (hB : ∀ u w, Nat.card {f : Path r →g H.G i // good f ∧ f 0 = u ∧ f (Fin.last r) = w} ≤ B) :
    ∃ w : H.V i, Nat.card {f : Path (r+1) →g H.G i // good (f ∘ dropLast r) ∧
        Link (H.G i) (r+1) A (f 0) (f (Fin.last (r+1)))} ≤
      H.n i * edges (Link (H.G i) (r+1) A) (points H i r w) ((H.G i).neighborFinset w) * B := by
  classical
  let G := H.G i
  let R := Link G (r+1) A
  let tags (w : H.V i) := G.neighborFinset w
  let Pair (w : H.V i) := (u : points H i r w) × ↥((tags w).filter (R u.val))
  let Code := (w : H.V i) × Pair w
  let Bucket (u w : H.V i) := {f : Path r →g G // good f ∧ f 0 = u ∧ f (Fin.last r) = w}
  let X := {f : Path (r+1) →g G // good (f ∘ dropLast r) ∧ R (f 0) (f (Fin.last (r+1)))}
  let arm (f : X) := f.val.comp (dropLast r).toHom
  let piv (f : X) := f.val (Fin.last r).castSucc
  have far (f : X) : f.val 0 ∈ points H i r (piv f) :=
    mem_image.mpr ⟨⟨arm f,by simp [arm,piv]⟩,mem_univ _,rfl⟩
  let code (f : X) : Code := ⟨piv f, ⟨_,far f⟩, ⟨f.val (Fin.last (r+1)),mem_filter.mpr
    ⟨(G.mem_neighborFinset _ _).mpr (adj_last f.val),f.prop.2⟩⟩⟩
  let encode (f : X) : (p : Code) × Bucket p.2.1.val p.1 :=
    ⟨code f,arm f,f.prop.1,rfl,by simp [code,piv,arm]⟩
  have inj : Injective encode := fun _ _ eq => Subtype.ext (ext_dropLast
    (congrArg (fun p => p.2.val) eq) (congrArg (fun p => p.1.2.2.val) eq))
  have hc (w) : Nat.card (Pair w) = edges R (points H i r w) (tags w) := by
    simp only [Pair, Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.card_coe,edges]
    exact Finset.sum_coe_sort (points H i r w) (fun u => ((tags w).filter (R u)).card)
  have hn : Nonempty (H.V i) := ⟨⟨0,H.npos i⟩⟩
  obtain ⟨w,_,hm⟩ := exists_max_image (univ : Finset (H.V i)) (fun w => Nat.card (Pair w)) univ_nonempty
  have hcode : Nat.card Code ≤ H.n i * edges R (points H i r w) (tags w) := by
    simpa only [Code,Nat.card_fin,hc w] using card_sigma_le (fun w' => hm w' (mem_univ _))
  exact ⟨w,(Nat.card_le_card_of_injective encode inj).trans ((card_sigma_le (fun p : Code => hB p.2.1.val p.1)).trans
    (Nat.mul_le_mul_right _ hcode))⟩

/-- The scale constant is chosen *before* the avoidance threshold. Pivot
vertices can be found at arbitrarily large degree scales. -/
theorem pivot_of_not_thin {r : ℕ} (arm : H.Light r) (bad : ¬ H.Thin (r+1) (r+1)) :
    ∃ C : ℕ, 0 < C ∧ ∀ A D₀ : ℕ, ∃ (i : ℕ) (w : H.V i), D₀ ≤ H.K*H.d i ∧
      (H.K*H.d i)^(r+1) ≤ C * edges (Link (H.G i) (r+1) A) (points H i r w) ((H.G i).neighborFinset w) := by
  classical
  unfold HostSeq.Thin at bad
  push Not at bad
  obtain ⟨ε,hε,hbad⟩ := bad
  obtain ⟨B,good,hg,hB⟩ := lift_light H arm (dropLast r) (show 0 < ε/2 by linarith)
  obtain ⟨C,hC⟩ := exists_nat_gt ((H.K : ℝ)^(r+1)*B/(ε/2))
  have hC' := (div_lt_iff₀ (show 0 < ε/2 by linarith)).mp hC
  have posK : 0 < H.K := by
    have v : H.V 0 := ⟨0,H.npos 0⟩
    have h := (H.degLo 0 v).trans (H.degHi 0 v); have := H.dpos 0
    by_contra! hn; rw [Nat.eq_zero_of_le_zero hn,zero_mul] at h; omega
  have hCpos : 0 < C := by exact_mod_cast (show (0:ℝ) < C from lt_of_le_of_lt (by positivity) hC)
  refine ⟨C,hCpos,?_⟩
  intro A D₀
  obtain ⟨i,hi,hg',hd⟩ := ((hbad A).and_eventually (hg.and (H.dgrow.eventually_ge_atTop D₀))).exists
  let test (z : ℕ) (f : Fin ((r+1)+1) → H.V z) := Link (H.G z) (r+1) A (f 0) (f (Fin.last (r+1)))
  let lost (z : ℕ) (f : Fin ((r+1)+1) → H.V z) := ¬good z (f ∘ dropLast r)
  let kept (z : ℕ) (f : Fin ((r+1)+1) → H.V z) := good z (f ∘ dropLast r) ∧ test z f
  have h₁ := H.mass_mono (Path (r+1)) (P := test) (Q := fun z f => lost z f ∨ kept z f) i
    (fun f hf => by by_cases hp : good i (f ∘ dropLast r); exact Or.inr ⟨hp,hf⟩; exact Or.inl hp)
  have h₂ := H.mass_or_le (Path (r+1)) lost kept i
  change ε ≤ H.mass (Path (r+1)) test i at hi
  change H.mass (Path (r+1)) lost i < ε/2 at hg'
  have hk : ε/2 ≤ H.mass (Path (r+1)) kept i := by linarith
  obtain ⟨w,hw⟩ := pivot_count H i r A B (good i) (hB i)
  refine ⟨i,w,hd.trans (Nat.le_mul_of_pos_left _ posK),?_⟩
  let E := edges (Link (H.G i) (r+1) A) (points H i r w) ((H.G i).neighborFinset w)
  unfold HostSeq.mass at hk
  rw [Nat.card_fin,Nat.add_sub_cancel] at hk
  have hl := (le_div_iff₀ (H.scale_pos _ _)).mp hk
  have hle : ε/2 * H.scale (r+1) i ≤ (H.n i : ℝ)*E*B := hl.trans (by exact_mod_cast hw)
  rw [HostSeq.scale] at hle
  have hn : (0 : ℝ) < H.n i := by exact_mod_cast H.npos i
  have hh : ε/2 * (H.d i : ℝ)^(r+1) ≤ E*B := by nlinarith only [hle,hn]
  have ht : ((H.K : ℝ)*H.d i)^(r+1) * (ε/2) ≤ (C : ℝ)*E*(ε/2) := calc
    _ = (H.K : ℝ)^(r+1) * (ε/2 * (H.d i : ℝ)^(r+1)) := by rw [mul_pow]; ring
    _ ≤ (H.K : ℝ)^(r+1)*(E*B) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hC'.le (show (0:ℝ) ≤ E by positivity)]
  exact_mod_cast le_of_mul_le_mul_right ht (show 0 < ε/2 by linarith)

end Erdos571.Upper.ShortPrep
