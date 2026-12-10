import Mathlib


namespace Erdos101.RobustCatalog
open Set


noncomputable def tol (n : ℕ) : ℝ := ((n:ℝ) + 1)⁻¹

theorem tol_antitone : Antitone tol := by
  intro a b hab
  exact inv_anti₀ (by positivity) (by gcongr)


theorem stable_threshold {X : ℕ → Type*} (loss : ∀ i, X i → ℝ) (rk : ∀ i, X i → ℕ)
    (near : ∀ n, ∃ i ≥ n, ∃ x, loss i x ≤ tol n)
    (bound : ∃ D n, ∀ i ≥ n, ∀ x, loss i x ≤ tol n → rk i x ≤ D) :
    ∃ N d : ℕ, (∀ i ≥ N, ∀ x, loss i x ≤ tol N → rk i x ≤ d) ∧
      ∃ (t : ℕ → ℕ) (x : ∀ j, X (t j)), StrictMono t ∧
        ∀ j, N ≤ t j ∧ loss (t j) (x j) ≤ tol j ∧ rk (t j) (x j) = d := by
  classical
  let P := fun d : ℕ => ∃ n, ∀ i ≥ n, ∀ x, loss i x ≤ tol n → rk i x ≤ d
  have hP : ∃ d, P d := bound
  let d := Nat.find hP
  obtain ⟨N, hN⟩ := Nat.find_spec hP
  have achieve (n : ℕ) : ∃ i ≥ max N n, ∃ x, loss i x ≤ tol n ∧ rk i x = d := by
    let m := max N n
    have hNm : N ≤ m := le_max_left ..
    have hnm : n ≤ m := le_max_right ..
    have hmax : ∀ i ≥ m, ∀ x, loss i x ≤ tol m → rk i x ≤ d := fun i hi x hx =>
      hN _ (hNm.trans hi) _ (hx.trans (tol_antitone hNm))
    by_contra! hn
    have hsmall (i : ℕ) (hi : i ≥ m) (x : X i) (hx : loss i x ≤ tol m) : rk i x < d :=
      lt_of_le_of_ne (hmax _ hi _ hx) (hn i hi x (hx.trans (tol_antitone hnm)))
    obtain ⟨i,hi,x,hx⟩ := near m
    have hpos := hsmall i hi x hx
    have hP' : P (d - 1) := ⟨m, fun i hi x hx => Nat.le_sub_one_of_lt (hsmall i hi x hx)⟩
    have hcontra : d ≤ d-1 := Nat.find_min' hP hP'
    omega
  choose f hf y hy using achieve
  have hf' (n : ℕ) : n ≤ f n := (le_max_right ..).trans (hf n)
  let g : ℕ → ℕ := Nat.rec 0 (fun _ a => f a + 1)
  have gsucc (n : ℕ) : g (n+1) = f (g n) + 1 := rfl
  have hg : StrictMono g := strictMono_nat_of_lt_succ fun n => by rw [gsucc]; exact Nat.lt_succ_of_le (hf' _)
  let t : ℕ → ℕ := f ∘ g
  have ht : StrictMono t := strictMono_nat_of_lt_succ fun n => by
    have h := hf' (g (n+1))
    change f (g n) < f (g (n+1))
    exact (show f (g n) < g (n+1) by rw [gsucc]; omega).trans_le h
  refine ⟨N,d,hN,t,(fun j => y (g j)),ht,fun j => ?_⟩
  exact ⟨(le_max_left ..).trans (hf _), (hy _).1.trans (tol_antitone (hg.id_le j)), (hy _).2⟩



structure Ternary (F κ ρ : Type*) where
  u : ρ → κ
  v : ρ → κ
  w : ρ → κ
  a : ρ → F
  b : ρ → F

namespace Ternary
variable {F κ ρ V : Type*} [Field F] [AddCommGroup V] [Module F V] (H : Ternary F κ ρ)

def Models (q : κ → V) : Prop := ∀ i, q (H.u i) = H.a i • q (H.v i) + H.b i • q (H.w i)

noncomputable def row (i : ρ) : κ →₀ F :=
  Finsupp.single (H.u i) 1 - H.a i • Finsupp.single (H.v i) 1 - H.b i • Finsupp.single (H.w i) 1

noncomputable def rel : Submodule F (κ →₀ F) := Submodule.span F (range H.row)

abbrev Space := (κ →₀ F) ⧸ H.rel

noncomputable def site (i : κ) : H.Space := H.rel.mkQ (Finsupp.single i 1)

theorem site_models : H.Models H.site := by
  intro i
  have hh : H.rel.mkQ (H.row i) = 0 := (Submodule.Quotient.mk_eq_zero H.rel).mpr
    (Submodule.subset_span (mem_range_self i))
  simpa only [row, site, map_sub, map_add, map_smul, sub_sub, sub_eq_zero] using hh

theorem site_span : Submodule.span F (range H.site) = ⊤ := by
  have htop : Submodule.span F (range (fun i : κ => Finsupp.single i (1:F))) = ⊤ :=
    (Finsupp.basisSingleOne (R := F) (ι := κ)).span_eq
  change Submodule.span F (range (H.rel.mkQ ∘ (fun i : κ => Finsupp.single i (1:F)))) = ⊤
  rw [range_comp, ← Submodule.map_span, htop, Submodule.map_top, LinearMap.range_eq_top]
  exact H.rel.mkQ_surjective


theorem factors {q : κ → V} (hq : H.Models q) :
    ∃ A : H.Space →ₗ[F] V, ∀ i, A (H.site i) = q i := by
  let f := Finsupp.linearCombination F q
  have hker : H.rel ≤ f.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change f (H.row i) = 0
    simp [row, f, hq i]
  refine ⟨H.rel.liftQ f hker, ?_⟩
  intro i
  change (H.rel.liftQ f hker) (Submodule.Quotient.mk (Finsupp.single i 1)) = q i
  simp [f]

theorem rank_le [Finite κ] {q : κ → V} (hq : H.Models q) :
    Module.finrank F ↥(Submodule.span F (range q)) ≤ Module.finrank F H.Space := by
  obtain ⟨A,hA⟩ := H.factors hq
  have hle : Submodule.span F (range q) ≤ A.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨H.site i,hA i⟩
  exact (Submodule.finrank_mono hle).trans A.finrank_range_le

noncomputable def twist (s : κ → Fˣ) : Ternary F κ ρ :=
  { H with a := fun i => (s (H.u i):F) * H.a i * ↑(s (H.v i))⁻¹,
           b := fun i => (s (H.u i):F) * H.b i * ↑(s (H.w i))⁻¹ }

theorem span_twist (q : κ → V) (s : κ → Fˣ) :
    Submodule.span F (range (fun i => (s i:F) • q i)) = Submodule.span F (range q) := by
  apply le_antisymm <;> apply Submodule.span_le.mpr <;> rintro _ ⟨i,rfl⟩
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  · exact (Submodule.smul_mem_iff _ (s i).ne_zero).mp (Submodule.subset_span (mem_range_self i))


theorem rank_le_of_twist [Finite κ] (s : κ → Fˣ) (q : κ → V) (hq : (H.twist s).Models q) :
    Module.finrank F ↥(Submodule.span F (range q)) ≤ Module.finrank F H.Space := by
  let q' := fun k => (↑(s k)⁻¹ : F) • q k
  have hq' : H.Models q' := by
    intro i
    have hh := hq i
    change q (H.u i) = _ at hh
    dsimp [q']
    rw [hh]
    simp [twist, smul_add, smul_smul, ← mul_assoc]
  have hh := H.rank_le hq'
  rwa [show Submodule.span F (range q') = _ from span_twist q (fun k => (s k)⁻¹)] at hh


theorem span_trim (q : κ → V) (hq : H.Models q) (lost : Finset κ) (star : κ → Finset ρ)
    (hu : ∀ k e, e ∈ star k → H.u e = k) (hv : ∀ k, InjOn H.v (star k))
    (hw : ∀ k, InjOn H.w (star k)) (hdeg : ∀ k ∈ lost, 2 * lost.card < (star k).card) :
    Submodule.span F (range (fun k : {k // k ∉ lost} => q k)) = Submodule.span F (range q) := by
  classical
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨k,rfl⟩; exact Submodule.subset_span (mem_range_self k.val)
  rintro _ ⟨k,rfl⟩
  have hkeep (k : κ) (hk : k ∉ lost) : q k ∈ Submodule.span F (range (fun k : {k // k ∉ lost} => q k)) :=
    Submodule.subset_span ⟨⟨k,hk⟩,rfl⟩
  by_cases hk : k ∈ lost
  · let cv := (star k).filter (fun e => H.v e ∈ lost)
    let cw := (star k).filter (fun e => H.w e ∈ lost)
    have hcv : cv.card ≤ lost.card := Finset.card_le_card_of_injOn H.v
      (fun i hi => (Finset.mem_filter.mp hi).2) ((hv k).mono (Finset.filter_subset _ _))
    have hcw : cw.card ≤ lost.card := Finset.card_le_card_of_injOn H.w
      (fun i hi => (Finset.mem_filter.mp hi).2) ((hw k).mono (Finset.filter_subset _ _))
    obtain ⟨e,he'⟩ : ∃ e ∈ star k, e ∉ cv ∪ cw := Finset.exists_mem_notMem_of_card_lt_card
      (lt_of_le_of_lt (Finset.card_union_le cv cw) (by have h := hdeg k hk; omega))
    rcases he' with ⟨he,hne⟩
    have hclean : H.v e ∉ lost ∧ H.w e ∉ lost := by simpa [cv,cw,he] using hne
    rw [←hu k e he, hq e]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hkeep _ hclean.1))
      (Submodule.smul_mem _ _ (hkeep _ hclean.2))
  · exact hkeep _ hk


theorem equiv_of_max [Finite κ] [FiniteDimensional F V] {q : κ → V} (hq : H.Models q)
    (hspan : Submodule.span F (range q) = ⊤) (hmax : Module.finrank F H.Space ≤ Module.finrank F V) :
    ∃ A : H.Space ≃ₗ[F] V, ∀ i, A (H.site i) = q i := by
  obtain ⟨A,hA⟩ := H.factors hq
  have hsur : Function.Surjective A := by
    apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [←hspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩; exact ⟨_, hA i⟩
  have hdim := le_antisymm hmax (LinearMap.finrank_le_finrank_of_surjective hsur)
  exact ⟨LinearEquiv.ofBijective A ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hsur,hsur⟩, hA⟩

end Ternary

namespace Trim
variable {κ ρ : Type*} [DecidableEq κ] [DecidableEq ρ]

def star (s : ρ → Finset κ) (E : Finset ρ) (x : κ) : Finset ρ := E.filter fun e => x ∈ s e

def inner (s : ρ → Finset κ) (E P : Finset ρ) (D : Finset κ) : Finset ρ :=
  (E \ P).filter fun e => Disjoint (s e) D

private theorem removed_le (s : ρ → Finset κ) {E A : Finset ρ} (hA : A ⊆ E)
    (P : Finset ρ) (D : Finset κ) :
    (A \ inner s E P D).card ≤ (A ∩ P).card + ∑ x ∈ D, (star s A x).card := by
  classical
  have sub : A \ inner s E P D ⊆ (A ∩ P) ∪ D.biUnion (star s A) := by
    intro e he
    obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp he
    by_cases h : e ∈ P
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hm,h⟩)
    · have hh : ¬ Disjoint (s e) D := fun hh => hn (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hA hm,h⟩,hh⟩)
      obtain ⟨x,hx,hD⟩ := Finset.not_disjoint_iff.mp hh
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x,hD,Finset.mem_filter.mpr ⟨hm,hx⟩⟩)
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans (Nat.add_le_add_left Finset.card_biUnion_le _))


theorem retrim (s : ρ → Finset κ) (U : Finset κ) (E P : Finset ρ) (hP : P ⊆ E)
    (k width B : ℕ) (hk : 0 < k) (cost : P.card * width ≤ k*k)
    (hends : ∀ e ∈ E, s e ⊆ U) (hwidth : ∀ e ∈ E, (s e).card ≤ width)
    (hdeg : ∀ x ∈ U, 3*k ≤ (star s E x).card) (hup : ∀ x ∈ U, (star s E x).card ≤ B)
    (hpair : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → (star s (star s E x) y).card ≤ 1) :
    ∃ D ⊆ U, ∃ G ⊆ E \ P, (∀ e ∈ G, s e ⊆ U \ D) ∧
      D.card*k ≤ P.card*width ∧ (E \ G).card ≤ P.card + D.card*B ∧
      ∀ x ∈ U \ D, k ≤ (star s G x).card := by
  classical
  let D := U.filter fun x => k ≤ (star s P x).card
  have hD : D ⊆ U := Finset.filter_subset _ _
  let G := inner s E P D
  have hG : G ⊆ E \ P := Finset.filter_subset _ _
  have hGE : G ⊆ E := hG.trans Finset.sdiff_subset
  have charge : D.card*k ≤ P.card * width := by
    calc
      _ = ∑ _x ∈ D, k := by simp
      _ ≤ ∑ x ∈ D, (star s P x).card := Finset.sum_le_sum (fun _ hx => (Finset.mem_filter.mp hx).2)
      _ = ∑ e ∈ P, (D.filter fun x => x ∈ s e).card :=
        Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun x e => x ∈ s e)
      _ ≤ ∑ _e ∈ P, width := Finset.sum_le_sum fun e he =>
        (Finset.card_le_card (show D.filter (fun x => x ∈ s e) ⊆ s e from fun _ hm => (Finset.mem_filter.mp hm).2)).trans
          (hwidth e (hP he))
      _ = _ := by simp
  have small : D.card ≤ k := Nat.le_of_mul_le_mul_right (charge.trans cost) hk
  refine ⟨D,hD,G,hG,?_,charge,?_,?_⟩
  · intro e he x hx
    exact Finset.mem_sdiff.mpr ⟨hends _ (hGE he) hx, (Finset.disjoint_left.mp (Finset.mem_filter.mp he).2) hx⟩
  · refine (removed_le s (Subset.rfl : E ⊆ E) P D).trans (Nat.add_le_add (Finset.card_le_card Finset.inter_subset_right) ?_)
    calc
      _ ≤ ∑ _x ∈ D, B := Finset.sum_le_sum (fun x hx => hup x (hD hx))
      _ = _ := by simp
  · intro x hx
    obtain ⟨hxU,hxn⟩ := Finset.mem_sdiff.mp hx
    have fresh : (star s P x).card < k := lt_of_not_ge fun hp => hxn (Finset.mem_filter.mpr ⟨hxU,hp⟩)
    let A := star s E x
    have ha : A ⊆ E := Finset.filter_subset _ _
    have hboth : A ∩ P ⊆ star s P x := by
      intro _ hm; obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hm
      exact Finset.mem_filter.mpr ⟨h₂,(Finset.mem_filter.mp h₁).2⟩
    have z : ∑ y ∈ D, (star s A y).card ≤ D.card := calc
      _ ≤ ∑ _y ∈ D, 1 := Finset.sum_le_sum fun y hy => hpair x hxU y (hD hy) (fun he => hxn (he ▸ hy))
      _ = _ := by simp
    have rem : (A \ G).card ≤ (star s P x).card + D.card :=
      (removed_le s ha P D).trans (Nat.add_le_add (Finset.card_le_card hboth) z)
    have keep : A ∩ G = star s G x := by
      ext e
      constructor
      · intro h; obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp h; exact Finset.mem_filter.mpr ⟨h₂,(Finset.mem_filter.mp h₁).2⟩
      · intro h; obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp h; exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hGE h₁,h₂⟩,h₁⟩
    have nh := Finset.card_sdiff_add_card_inter A G
    rw [keep] at nh
    have hi : 3*k ≤ A.card := hdeg _ hxU
    omega

end Trim
end Erdos101.RobustCatalog
