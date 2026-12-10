import Submission.Proof.Work3.RealSliceRank
import Submission.Proof.Work3.JointWalls

/-! # High and low gates of the nonpositive-sector chart

Endpoints can use any raw coordinate system in which a normalized homogeneous label is a
bounded-degree polynomial lifting and the raw tuple is recovered by an affine-linear map.
This includes both a full Witt affine red chart and the quadratic graph chart on the blue
null cone. The witness coordinates are the original `Fin (A+B-1)` throughout. -/

noncomputable section
namespace Erdos1083.ZoneGates
open ZoneChart SliceRank RQE RealRank Set MvPolynomial

variable {ι σ : Type*} {A B : ℕ}

/-- Joint predicate: independent endpoint and witness guard sets and one true chart wall. -/
def guarded (N : Set (ι → ℝ)) (W : Set (σ → ℝ)) (p : MvPolynomial (ι ⊕ σ) ℝ) :
    Set (ι ⊕ σ → ℝ) := {v | (v ∘ Sum.inl) ∈ N ∧ (v ∘ Sum.inr) ∈ W ∧ eval v p = 0}

@[simp] theorem mem_guarded (N : Set (ι → ℝ)) (W : Set (σ → ℝ)) (p : MvPolynomial (ι ⊕ σ) ℝ)
    (x : ι → ℝ) (y : σ → ℝ) : Sum.elim x y ∈ guarded N W p ↔
      x ∈ N ∧ y ∈ W ∧ eval (Sum.elim x y) p = 0 := Iff.rfl

/-- Restricting the joint wall by two guards uses the same degree (up to a larger
uniform budget); both guard dictionaries remain on their own native coordinates. -/
theorem guarded_format {N : Set (ι → ℝ)} {W : Set (σ → ℝ)} {n z d : ℕ}
    (hN : HasFormat (RingHom.id ℝ) N n) (hW : HasFormat (RingHom.id ℝ) W z)
    (p : MvPolynomial (ι ⊕ σ) ℝ) (hd : p.totalDegree ≤ d) :
    HasFormat (RingHom.id ℝ) (guarded N W p) (n+z+d+1) := by
  classical
  obtain ⟨U,hu⟩ := hN
  obtain ⟨T,ht⟩ := hW
  let E := U.image (rename Sum.inl : MvPolynomial ι ℝ → MvPolynomial (ι ⊕ σ) ℝ)
  let F := T.image (rename Sum.inr : MvPolynomial σ ℝ → MvPolynomial (ι ⊕ σ) ℝ)
  refine ⟨insert p (E ∪ F), ?_, ?_, ?_⟩
  · have hE : E.card ≤ n := Finset.card_image_le.trans hu.card_le
    have hF : F.card ≤ z := Finset.card_image_le.trans ht.card_le
    exact (Finset.card_insert_le ..).trans (by have := Finset.card_union_le E F; omega)
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · omega
    rcases Finset.mem_union.mp hq with hq | hq
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hq
      exact (totalDegree_rename_le ..).trans ((hu.degree_le _ ha).trans (by omega))
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hq
      exact (totalDegree_rename_le ..).trans ((ht.degree_le _ ha).trans (by omega))
  · intro u v h
    have h₁ := hu.controls (u ∘ Sum.inl) (v ∘ Sum.inl) fun q hq => by
      simpa only [eval₂_rename] using h _ (Finset.mem_insert_of_mem (Finset.mem_union_left F <|
        Finset.mem_image_of_mem (rename Sum.inl) hq))
    have h₂ := ht.controls (u ∘ Sum.inr) (v ∘ Sum.inr) fun q hq => by
      simpa only [eval₂_rename] using h _ (Finset.mem_insert_of_mem (Finset.mem_union_right E <|
        Finset.mem_image_of_mem (rename Sum.inr) hq))
    have h₃ := h p (Finset.mem_insert_self p _)
    simp only [eval₂_id] at h₃
    refine and_congr h₁ (and_congr h₂ ?_)
    rw [← (sign_eq_zero_iff (a := eval u p)), h₃, sign_eq_zero_iff]

/-- At a real parameter, a fiber still has the input total degree and input row count. -/
theorem fiber_format {S : Set (ι ⊕ σ → ℝ)} {n : ℕ} (h : HasFormat (RingHom.id ℝ) S n)
    (q : ι → ℝ) : HasFormat (RingHom.id ℝ) (fiberSet S q) n := by
  classical
  obtain ⟨T,hT⟩ := h
  refine ⟨T.image (specializeParameters (RingHom.id ℝ) q), Finset.card_image_le.trans hT.card_le,
    ?_, fun x y hh => hT.controls _ _ ?_⟩
  · rintro p hp
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hp
    exact (totalDegree_specializeParameters_le ..).trans (hT.degree_le _ hr)
  · intro p hp
    have hs := hh _ (Finset.mem_image_of_mem (specializeParameters (RingHom.id ℝ) q) hp)
    simpa only [eval₂_specializeParameters, RingHom.id_comp, RingHom.coe_id, Function.id_comp] using hs

/-- A chart input before affine or quadratic lifting. All geometric data are over ℝ;
no algebraic condition or coefficient-field computation is imposed on the left inverse. -/
structure Readout (ι : Type*) (A k : ℕ) where
  slots : LabelVar A k → MvPolynomial ι ℝ
  read : ZLabel A k →ₗ[ℝ] (ι → ℝ)
  offset : ι → ℝ
  grade : ZLabel A k →ₗ[ℝ] ℝ

def Readout.lift (r : Readout ι A (B-A)) (u : ι → ℝ) : ZLabel A (B-A) :=
  (labelCoords A _).symm (eval u ∘ r.slots)

/-- The two grade/readout identities need only hold on the endpoint guard. -/
def Readout.NormalOn (r : Readout ι A (B-A)) (N : Set (ι → ℝ)) : Prop :=
  ∀ u ∈ N, r.grade (r.lift u) = 1 ∧ r.offset + r.read (r.lift u) = u

def blue (hA : 2 ≤ A) (hAB : A ≤ B) (K : ChartKey A) (r : Readout ι A (B-A))
    (N : Set (ι → ℝ)) (W : Set (Fin (A+B-1) → ℝ)) := guarded N W (blueWallSubst hA hAB K r.slots)

def red (hA : 2 ≤ A) (hAB : A ≤ B) (K : ChartKey A) (r : Readout ι A (B-A))
    (N : Set (ι → ℝ)) (W : Set (Fin (A+B-1) → ℝ)) := guarded N W (redWallSubst hA hAB K r.slots)

theorem blue_fiber [Fintype ι] (hA : 2 ≤ A) (hAB : A ≤ B) (K : ChartKey A)
    (r : Readout ι A (B-A)) {N : Set (ι → ℝ)} (h : r.NormalOn N) (W : Set (Fin (A+B-1) → ℝ))
    (w : Fin (A+B-1) → ℝ) : dim (labelFiber (blue hA hAB K r N W) w) ≤ A-1 := by
  refine (dim_slice_le (blueFiber hA hAB K w) r.read r.grade r.offset (fun u hu => ?_)).trans ?_
  · obtain ⟨hu',_,hp⟩ := (mem_guarded ..).mp hu
    refine ⟨r.lift u,?_,h u hu'⟩
    apply (blueWall_zero_iff hA hAB K w _).mp
    exact (eval_blueWallSubst hA hAB K r.slots u w).symm.trans hp
  · have := (chart_fiber_ranks hA hAB K w).1; omega

theorem red_fiber [Fintype ι] (hA : 2 ≤ A) (hAB : A ≤ B) (K : ChartKey A)
    (r : Readout ι A (B-A)) {N : Set (ι → ℝ)} (h : r.NormalOn N) (W : Set (Fin (A+B-1) → ℝ))
    (w : Fin (A+B-1) → ℝ) : dim (labelFiber (red hA hAB K r N W) w) ≤ B := by
  refine (dim_slice_le (redFiber hA hAB K w) r.read r.grade r.offset (fun u hu => ?_)).trans ?_
  · obtain ⟨hu',_,hp⟩ := (mem_guarded ..).mp hu
    refine ⟨r.lift u,?_,h u hu'⟩
    apply (redWall_zero_iff hA hAB K w _).mp
    exact (eval_redWallSubst hA hAB K r.slots u w).symm.trans hp
  · have := (chart_fiber_ranks hA hAB K w).2; omega

/-- First forbidden witness trace rank, including the *strict* comparison. -/
def gate (H z u : ℕ) : ℕ := z*u/H+1

theorem threshold_bound {H z u : ℕ} (hz : z ≤ H) (hu : u ≤ H) (hH : 0 < H) :
    z+u ≤ H+z*u/H := by
  have hh : (z+u)*H ≤ H*H+z*u := by
    have h₁ : (0 : ℤ) ≤ H-z := sub_nonneg.mpr (by exact_mod_cast hz)
    have h₂ : (0 : ℤ) ≤ H-u := sub_nonneg.mpr (by exact_mod_cast hu)
    exact_mod_cast (show ((z : ℤ)+u)*H ≤ (H : ℤ)*H+(z : ℤ)*u by nlinarith [mul_nonneg h₁ h₂])
  simpa only [Nat.mul_div_cancel _ hH, Nat.mul_add_div hH] using (Nat.div_le_div_right (c := H) hh)

theorem dim_le_slots [Fintype σ] (W : Set (σ → ℝ)) : dim W ≤ Fintype.card σ :=
  Finset.sup_le fun I _ => I.card_le_univ

/-- Uniform data for a single joint relation: projection dictionaries on the high
endpoint set *and* every true witness fiber. Selected low labels thus supply equations
on every projected sample needed by a witness cut. -/
structure GateData (S : Set (ι ⊕ σ → ℝ)) (t k D : ℕ) [Fintype ι] : Prop where
  high_dim : dim (rankMask S t) ≤ k
  high_dict : BoundedProjectionDicts ℝ (rankMask S t) D
  trace_dict : ∀ q, BoundedProjectionDicts ℝ (fiberSet S q) D

/-- Universal budgets for low samples and high endpoints on a graded chart. -/
theorem uniform_chart [Fintype ι] (hA : 2 ≤ A) (hAB : A ≤ B) (Nfmt Wfmt d : ℕ) :
    ∃ D : ℕ, ∀ (K : ChartKey A) (r : Readout ι A (B-A))
      (_ : ∀ i, (r.slots i).totalDegree ≤ d) (N : Set (ι → ℝ))
      (_ : HasFormat (RingHom.id ℝ) N Nfmt) (_ : r.NormalOn N) (W : Set (Fin (A+B-1) → ℝ))
      (_ : HasFormat (RingHom.id ℝ) W Wfmt),
      GateData (blue hA hAB K r N W) (gate (A+B-1) (dim W) (A-1)) (A+B-2) D ∧
      GateData (red hA hAB K r N W) (gate (A+B-1) (dim W) (B-1)) (A+B-1) D := by
  let H := A+B-1
  let n := Nfmt+Wfmt+2*(d+6)+1
  obtain ⟨C,hC⟩ := uniform_rankMask ι (Fin H) n
  obtain ⟨C',hC'⟩ := uniform_format_projectDicts (Fin H) n
  refine ⟨max C C', fun K r hr N hN hNorm W hW => ?_⟩
  have aux (p : MvPolynomial (ι ⊕ Fin H) ℝ) (hd : p.totalDegree ≤ 2*(d+6)) (m k t : ℕ)
      (hc : ∀ w ∈ W, dim (labelFiber (guarded N W p) w) ≤ m)
      (ht : dim W + m - t ≤ k) : GateData (guarded N W p) t k (max C C') := by
    have hS : HasFormat (RingHom.id ℝ) (guarded N W p) n := guarded_format hN hW p hd
    have hinc : witnesses (guarded N W p) ⊆ W := fun _ ⟨_,hq⟩ => ((mem_guarded ..).mp hq).2.1
    have hd' := hC (guarded N W p) hS W hinc m hc t
    refine ⟨hd'.1.trans ht, hd'.2.mono_budget (le_max_left ..),fun q => ?_⟩
    exact (hC' ℝ _ (fiber_format hS q)).mono_budget (le_max_right ..)
  have hz : dim W ≤ H := (dim_le_slots W).trans_eq (Fintype.card_fin _)
  have Hb : dim W + (A-1) ≤ H + dim W*(A-1)/H :=
    threshold_bound hz (by dsimp [H]; omega) (by dsimp [H]; omega)
  have Hr : dim W + (B-1) ≤ H + dim W*(B-1)/H :=
    threshold_bound hz (by dsimp [H]; omega) (by dsimp [H]; omega)
  constructor
  · refine aux _ ((blueWallSubst_degree hA hAB K r.slots hr).trans (by omega)) (A-1) _ _
      (fun w _ => blue_fiber hA hAB K r hNorm W w) ?_
    change dim W + (A-1) - (dim W*(A-1)/H+1) ≤ A+B-2
    omega
  · refine aux _ (redWallSubst_degree hA hAB K r.slots hr) B _ _
      (fun w _ => red_fiber hA hAB K r hNorm W w) ?_
    change dim W + B - (dim W*(B-1)/H+1) ≤ A+B-1
    omega

/-- The full high support is itself a bounded-format endpoint input. -/
theorem GateData.high_format [Fintype ι] {S : Set (ι ⊕ σ → ℝ)} {t k D : ℕ}
    (d : GateData S t k D) : HasFormat (RingHom.id ℝ) (rankMask S t) D := by
  apply (hasFormat_iff_boundedDict (K := ℝ)).mpr
  have h := d.high_dict.embedding (Function.Embedding.refl ι)
  change BoundedDict ℝ (id '' rankMask S t) D D at h
  simpa only [image_id] using h

/-- On each low trace, one controlled relation vanishes on its *entire* projected
fiber, with no smoothness, active-slot or other coordinate condition needed. -/
theorem GateData.low_relation [Fintype ι] {S : Set (ι ⊕ σ → ℝ)} {t k D : ℕ} (d : GateData S t k D)
    {q : ι → ℝ} (hlow : q ∉ rankMask S t) (e : Fin t ↪ σ) :
    ∃ p : MvPolynomial (Fin t) ℝ, p ≠ 0 ∧ p.totalDegree ≤ D*D ∧ ∀ w ∈ fiberSet S q, eval (w ∘ e) p = 0 := by
  obtain ⟨T,hT,hnum,hdeg⟩ := (d.trace_dict q).embedding e
  obtain ⟨p,hp,hb,hz⟩ := vanisher hT (fun hh => hlow ⟨e,hh⟩) hdeg
  exact ⟨p,hp,hb.trans (Nat.mul_le_mul_right _ hnum), fun w hw => hz _ ⟨w,hw,rfl⟩⟩

end Erdos1083.ZoneGates
