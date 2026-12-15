import Submission.Window

/-!
# Rigidity of functions in the rising-factorial window

Vanishing on all but finitely many fibres implies vanishing everywhere.  We use
that for a generic `x` the two monic equations give a full Cartesian product of
simple roots.
-/
namespace Erdos478.Win
noncomputable section
open Polynomial Finset
variable {Ω K : Type*} [Field K] {x y z : Ω → K} {h g n : ℕ}

def pol (K : Type*) [Field K] (h : ℕ) : K[X] := ∏ j ∈ range h, (X+C (j+1:K))

lemma pol_deg (K : Type*) [Field K] (h : ℕ) : (pol K h).natDegree = h := by
  rw [pol, natDegree_prod_of_monic _ _ (fun _ _ => monic_X_add_C _)]
  simp only [natDegree_X_add_C, Finset.sum_const,card_range,smul_eq_mul,Nat.mul_one]

lemma pol_eval (a : K) (h : ℕ) : (pol K h).eval a = rise h a 1 := by
  simp [pol,rise,eval_prod]

lemma der_ne (hh : 0 < h) (hh' : (h:K) ≠ 0) : derivative (pol K h) ≠ 0 := by
  intro he
  have h₁ := congrArg (fun Q : K[X] => Q.coeff (h-1)) he
  have h₂ : (pol K h).coeff h ≠ 0 := by
    conv => lhs; arg 2; rw [← pol_deg K h]
    exact leadingCoeff_ne_zero.mpr (by intro ht; have := pol_deg K h; rw [ht,natDegree_zero] at this; omega)
  have hc : (↑(h-1):K)+1 = h := by rw [Nat.cast_sub hh,Nat.cast_one]; ring
  simp only [coeff_derivative, Nat.sub_add_cancel hh,hc,coeff_zero] at h₁
  exact (mul_ne_zero h₂ hh') h₁

lemma generic_roots [IsAlgClosed K] (hh : 0 < h) (hh' : (h:K) ≠ 0) {d : ℕ}
    (hd : 0 < d) (i : ℕ) : ∃ U : Finset K, ∀ a ∉ U,
    ∃ S : Finset K, #S = h ∧ ∀ b ∈ S, rise h b 1 = rise d (a+i) 1 := by
  classical
  let R := (derivative (pol K h)).roots.toFinset
  let q := fun c : K => pol K d - C (rise h c 1)
  let T := R.biUnion fun c => (q c).roots.toFinset
  refine ⟨T.image (fun t => t-(i:K)), ?_⟩
  intro a ha
  let Q := pol K h - C (rise d (a+i) 1)
  have hQ : Q.natDegree = h := by rw [show Q = _ from rfl,natDegree_sub_C,pol_deg]
  have hn : Q ≠ 0 := by intro ht; rw [ht,natDegree_zero] at hQ; omega
  have hs : Q.Separable := by
    apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K Q Q.derivative).mpr
    intro b
    change Q.eval b ≠ 0 ∨ Q.derivative.eval b ≠ 0
    simp only [Q,derivative_sub,derivative_C,sub_zero,eval_sub,eval_C,pol_eval]
    by_contra! he
    have hqd : q b ≠ 0 := by
      have h₁ : (q b).natDegree = d := by unfold q; rw [natDegree_sub_C, pol_deg]
      intro ht; rw [ht,natDegree_zero] at h₁; omega
    apply ha
    refine mem_image.mpr ⟨a+(i:K),mem_biUnion.mpr ⟨b,?_,?_⟩,add_sub_cancel_right _ _⟩
    · exact Multiset.mem_toFinset.mpr ((mem_roots (der_ne hh hh')).mpr he.2)
    · rw [Multiset.mem_toFinset,mem_roots hqd]
      change (q b).eval (a+i) = 0
      rw [show q b = pol K d - C (rise h b 1) from rfl,eval_sub,eval_C,pol_eval]
      exact sub_eq_zero.mpr (sub_eq_zero.mp he.1).symm
  refine ⟨Q.roots.toFinset,?_,?_⟩
  · rw [Multiset.toFinset_card_of_nodup (nodup_roots hs),←(IsAlgClosed.splits Q).natDegree_eq_card_roots,hQ]
  · intro b hb
    rw [Multiset.mem_toFinset,mem_roots hn] at hb
    simpa only [IsRoot,Q,eval_sub,eval_C,pol_eval,sub_eq_zero] using hb

private lemma degP (K : Type*) [Field K] {i h : ℕ} (hi : i < h) :
    Deg (fun b : K => rise i b 1) (h-1) :=
  ⟨pol K i,by rw [pol_deg];omega,fun _ => pol_eval _ _⟩

private lemma repr {f : Ω → K} (hf : f ∈ win x y z 1 n h g) :
    ∃ F : K → K → K → K,
    (∀ u, F (x u) (y u) (z u) = f u) ∧
    (∀ b c, Deg (fun a => F a b c) n) ∧
    (∀ a c, Deg (fun b => F a b c) (h-1)) ∧
    (∀ a b, Deg (fun c => F a b c) (g-1)) := by
  induction hf using Submodule.span_induction with
  | mem _ hu =>
    obtain ⟨⟨a,b,c⟩,rfl⟩ := hu
    refine ⟨fun s t w => s^a.val * rise b t 1 * rise c w 1,?_,?_,?_,?_⟩
    · simp [term,P]
    · intro t w
      exact (((Deg.power K a.val).mul (Deg.const _)).mul (Deg.const _)).mono a.isLt.le
    · intro s w
      exact ((Deg.const _).mul (degP K b.isLt)).mul (Deg.const _) |>.mono (by omega)
    · intro s t
      exact ((Deg.const _).mul (degP K c.isLt)).mono (by omega)
  | zero =>
    refine ⟨fun _ _ _ => 0,fun _ => rfl,?_,?_,?_⟩ <;>
      exact fun _ _ => (Deg.const _).mono (Nat.zero_le _)
  | add u v _ _ hi hj =>
    obtain ⟨F,hF,f₁,f₂,f₃⟩ := hi
    obtain ⟨G,hG,g₁,g₂,g₃⟩ := hj
    exact ⟨fun a b c => F a b c + G a b c,fun u => by simp only [hF,hG,Pi.add_apply],
      fun b c => (f₁ b c).add (g₁ b c), fun a c => (f₂ a c).add (g₂ a c),
      fun a b => (f₃ a b).add (g₃ a b)⟩
  | smul t u _ hi =>
    obtain ⟨F,hF,f₁,f₂,f₃⟩ := hi
    refine ⟨fun a b c => t * F a b c,fun u => by simp only [hF,Pi.smul_apply,smul_eq_mul],?_,?_,?_⟩
    · exact fun b c => ((Deg.const t).mul (f₁ b c)).mono (by omega)
    · exact fun a c => ((Deg.const t).mul (f₂ a c)).mono (by omega)
    · exact fun a b => ((Deg.const t).mul (f₃ a b)).mono (by omega)

private lemma deg_zero {f : K → K} {S : Finset K} (hf : Deg f n) (hn : n < #S)
    (h₁ : ∀ a ∈ S, f a = 0) (u : K) : f u = 0 := by
  obtain ⟨P,hp,he⟩ := hf
  have hP := eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
    (Subtype.val_injective (p := fun t => t ∈ S)) (fun i => by rw [he];exact h₁ i i.prop)
    (by simpa using hp.trans_lt hn)
  rw [← he,hP,eval_zero]

/-- A pointwise polynomial on the full family of fibres cannot be supported over a
finite set of base points. -/
lemma no_torsion [IsAlgClosed K] (hh : 0 < h) (hg : 0 < g)
    (hh' : (h:K) ≠ 0) (hg' : (g:K) ≠ 0) {d d' : ℕ} (hd : 0 < d) (hd' : 0 < d')
    {i j : ℕ} (hu : ∀ a b c : K,
      rise h b 1 = rise d (a+i) 1 → rise g c 1 = rise d' (a+j) 1 →
      ∃ u, x u = a ∧ y u = b ∧ z u = c)
    {f : Ω → K} (hf : f ∈ win x y z 1 n h g) (T : Finset K)
    (hz : ∀ u, x u ∉ T → f u = 0) : f = 0 := by
  classical
  obtain ⟨F,hF,f₁,f₂,f₃⟩ := repr hf
  obtain ⟨A,hA⟩ := generic_roots hh hh' hd i
  obtain ⟨B,hB⟩ := generic_roots hg hg' hd' j
  have H : ∀ a ∉ T ∪ A ∪ B, ∀ b c, F a b c = 0 := by
    intro a ha b c
    simp only [mem_union,not_or] at ha
    obtain ⟨U,hU,eU⟩ := hA a ha.1.2
    obtain ⟨V,hV,eV⟩ := hB a ha.2
    apply deg_zero (f₂ a c) (show h-1 < #U by omega) _ b
    intro t ht
    apply deg_zero (f₃ a t) (show g-1 < #V by omega) _ c
    intro v hv
    obtain ⟨u,rfl,rfl,rfl⟩ := hu a t v (eU _ ht) (eV _ hv)
    exact (hF u).trans (hz u ha.1.1)
  funext u
  obtain ⟨Q,_,hQ⟩ := f₁ (y u) (z u)
  have h : Q = 0 := by
    by_contra hn
    obtain ⟨a,ha⟩ := (T ∪ A ∪ B ∪ Q.roots.toFinset).exists_notMem
    exact ha (mem_union.mpr (.inr (Multiset.mem_toFinset.mpr ((mem_roots hn).mpr
      ((hQ _).trans (H _ (fun hh => ha (mem_union.mpr (.inl hh))) _ _))))) )
  change f u = 0
  exact (hF u).symm.trans (((hQ (x u)).symm).trans (by rw [h,eval_zero]))

end
end Erdos478.Win
