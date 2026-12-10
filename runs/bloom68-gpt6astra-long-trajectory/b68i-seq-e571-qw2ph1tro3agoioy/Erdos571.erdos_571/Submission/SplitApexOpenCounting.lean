import Submission.SplitApexOpenBasic

/-!
# Positive ordinary count of clean SIMPLE open paths

The already proved stationary-tree collision bound supplies the simple-path
count (with a stronger degree cutoff than the elementary maximum-degree walk
bound). All bad-window losses are UNWEIGHTED actual path counts, extended in
the original host with `restriction_fibre_le`. There is no cyclic source.
-/
noncomputable section
set_option linter.style.openClassical false
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.SplitApex.Open
open SimpleGraph Finset OrientedTheta StationaryTree
variable {W : Type*} [Fintype W] (G : SimpleGraph W)

abbrev BadWindow (n : ℕ) := {a : Fin (n+4) × Fin (n+4) //
  2 ≤ a.1.val ∧ a.1.val ≤ n+1 ∧ a.2.val+a.1.val ≤ n+3}

def windowPaths (F : ℕ → ℕ) (n : ℕ) (a : BadWindow n) : Finset (Path G (n+3)) :=
  univ.filter (fun p => Bad G F a.val.1.val
    (p.subpath a.val.1.val a.val.2.val a.property.2.2))

def nonclean (F : ℕ → ℕ) (n : ℕ) : Finset (Path G (n+3)) :=
  univ.filter (fun p => ¬ Clean G F n p)

theorem badWindow_card_le (n : ℕ) : Fintype.card (BadWindow n) ≤ (n+4)^2 := by
  have h := Fintype.card_le_of_injective
    (Subtype.val : BadWindow n → Fin (n+4) × Fin (n+4)) Subtype.val_injective
  simpa only [Fintype.card_prod,Fintype.card_fin,pow_two] using h

theorem nonclean_has_bad (F : ℕ → ℕ) (n : ℕ) (p : Path G (n+3))
    (h : ¬ Clean G F n p) : ∃ a : BadWindow n, p ∈ windowPaths G F n a := by
  unfold Clean at h
  push Not at h
  obtain ⟨k,hk,hkn,r,hr,hbad⟩ := h
  obtain ⟨j,s,hj,hjk,hs,hb⟩ := nongood_has_bad G F k (p.subpath k r hr) hbad
  let a : BadWindow n := ⟨(⟨j,by omega⟩,⟨r+s,by omega⟩),hj,by dsimp; omega,by dsimp; omega⟩
  refine ⟨a,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  simpa only [Path.subpath_comp] using hb

/-- Extension costs are powers of the ORIGINAL maximum degree. -/
theorem windowPaths_card_le (F : ℕ → ℕ) (n b : ℕ)
    (hmax : ∀ v, G.degree v ≤ b) (a : BadWindow n) :
    (windowPaths G F n a).card ≤
      (badAdmissiblePaths G F a.val.1.val).card*b^(n+3-a.val.1.val) := by
  apply card_le_mul_fibres (windowPaths G F n a) (badAdmissiblePaths G F a.val.1.val)
    (fun p => p.subpath a.val.1.val a.val.2.val a.property.2.2) _
  · intro p hp
    simp only [windowPaths,mem_filter,mem_univ,true_and] at hp
    simpa only [badAdmissiblePaths,mem_filter,mem_univ,true_and] using hp
  · intro q _
    convert restriction_fibre_le G b hmax (n+3) a.val.1.val a.val.2.val a.property.2.2
      (windowPaths G F n a) q using 1
    congr 1
    ext p
    simp only [mem_filter]

/-- A deliberately wasteful fixed coefficient pays the sum of all windows. -/
def windowCoefficient (n K : ℕ) : ℕ := (n+4)^2*K^(n+3)
def badTolerance (n K : ℕ) : ℕ := 4*windowCoefficient n K

theorem windowCoefficient_pos (n K : ℕ) (hK : 1 ≤ K) : 0 < windowCoefficient n K := by
  unfold windowCoefficient
  positivity

theorem badTolerance_pos (n K : ℕ) (hK : 1 ≤ K) : 1 ≤ badTolerance n K := by
  have := windowCoefficient_pos n K hK
  unfold badTolerance
  omega

theorem nonclean_count (F : ℕ → ℕ) (n K d T : ℕ) (hK : 1 ≤ K)
    (hmax : ∀ v, G.degree v ≤ K*d)
    (hbad : ∀ j, 2 ≤ j → j ≤ n+1 →
      T*(badAdmissiblePaths G F j).card ≤ Fintype.card W*d^j) :
    T*(nonclean G F n).card ≤ windowCoefficient n K*(Fintype.card W*d^(n+3)) := by
  have hcover : nonclean G F n ⊆ univ.biUnion (windowPaths G F n) := by
    intro p hp
    obtain ⟨a,ha⟩ := nonclean_has_bad G F n p (mem_filter.mp hp).2
    exact mem_biUnion.mpr ⟨a,mem_univ _,ha⟩
  have hw (a : BadWindow n) : T*(windowPaths G F n a).card ≤
      K^(n+3)*(Fintype.card W*d^(n+3)) := by
    have haj : a.val.1.val ≤ n+3 := by have := a.property; omega
    calc
      _ ≤ T*((badAdmissiblePaths G F a.val.1.val).card*(K*d)^(n+3-a.val.1.val)) :=
        Nat.mul_le_mul_left T (windowPaths_card_le G F n (K*d) hmax a)
      _ = (T*(badAdmissiblePaths G F a.val.1.val).card)*(K*d)^(n+3-a.val.1.val) := by ring
      _ ≤ (Fintype.card W*d^a.val.1.val)*(K*d)^(n+3-a.val.1.val) :=
        Nat.mul_le_mul_right _ (hbad _ a.property.1 a.property.2.1)
      _ = K^(n+3-a.val.1.val)*(Fintype.card W*d^(n+3)) := by
        rw [mul_pow]
        have he : a.val.1.val+(n+3-a.val.1.val) = n+3 := Nat.add_sub_of_le haj
        calc
          _ = K^(n+3-a.val.1.val)*(Fintype.card W*(d^a.val.1.val*d^(n+3-a.val.1.val))) := by ring
          _ = _ := by rw [←pow_add,he]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hK (Nat.sub_le _ _))
  calc
    _ ≤ T*(univ.biUnion (windowPaths G F n)).card := Nat.mul_le_mul_left _ (card_le_card hcover)
    _ ≤ T*∑ a : BadWindow n, (windowPaths G F n a).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ a : BadWindow n, T*(windowPaths G F n a).card := mul_sum _ _ _
    _ ≤ ∑ _a : BadWindow n, K^(n+3)*(Fintype.card W*d^(n+3)) := sum_le_sum (fun a _ => hw a)
    _ = Fintype.card (BadWindow n)*(K^(n+3)*(Fintype.card W*d^(n+3))) := by simp
    _ ≤ (n+4)^2*(K^(n+3)*(Fintype.card W*d^(n+3))) :=
      Nat.mul_le_mul_right _ (badWindow_card_le n)
    _ = _ := by unfold windowCoefficient; ring

/-- The finite simple-path count, paying collisions before bad windows. -/
theorem simple_paths_lower [Nonempty W] (n d : ℕ) (hd : 4*(n+4)^2 ≤ d)
    (hmin : ∀ v, d ≤ G.degree v) :
    3*(Fintype.card W*d^(n+3)) ≤ 4*Fintype.card (Path G (n+3)) := by
  have hdp : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hdpR : (0 : ℝ) < d := by exact_mod_cast hdp
  have hminR : ∀ v, (d : ℝ) ≤ G.degree v := fun v => by exact_mod_cast hmin v
  have hG : ∀ v, 0 < G.degree v := fun v => lt_of_lt_of_le hdp (hmin v)
  have hT := BlockEntropy.Source.path_isTree (n+3)
  have he : (pathGraph ((n+3)+1)).edgeFinset.card = n+3 := by
    have h := hT.card_edgeFinset
    rw [Fintype.card_fin] at h
    omega
  have h := card_copies_ge G hG hdpR hminR hT (by rw [he]; omega)
  rw [he,Fintype.card_fin] at h
  have hchoose : (Nat.choose (n+4) 2 : ℝ)/(d:ℝ) ≤ 1/4 := by
    apply (div_le_iff₀ hdpR).mpr
    have hc : (Nat.choose (n+4) 2 : ℝ) ≤ ((n+4 : ℕ) : ℝ)^2 := by
      exact_mod_cast Nat.choose_le_pow (n+4) 2
    have hdR : 4*((n+4 : ℕ) : ℝ)^2 ≤ d := by exact_mod_cast hd
    linarith
  have hp : (0 : ℝ) ≤ (Fintype.card W : ℝ)*(d:ℝ)^(n+3) := by positivity
  have hh := mul_le_mul_of_nonneg_right (show (3/4:ℝ) ≤ 1-(Nat.choose (n+4) 2 : ℝ)/(d:ℝ) by linarith) hp
  have hout : (3 : ℝ)*((Fintype.card W : ℝ)*(d:ℝ)^(n+3)) ≤
      4*Fintype.card (Path G (n+3)) := by linarith
  exact_mod_cast hout

/-- At least half the ordinary `N d^(n+3)` mass is clean and SIMPLE. -/
theorem clean_paths_lower [Nonempty W] (F : ℕ → ℕ) (n K d : ℕ) (hK : 1 ≤ K)
    (hd : 4*(n+4)^2 ≤ d) (hmin : ∀ v, d ≤ G.degree v) (hmax : ∀ v, G.degree v ≤ K*d)
    (hbad : ∀ j, 2 ≤ j → j ≤ n+1 →
      badTolerance n K*(badAdmissiblePaths G F j).card ≤ Fintype.card W*d^j) :
    Fintype.card W*d^(n+3) ≤ 2*(cleanPaths G F n).card := by
  have hn := nonclean_count G F n K d (badTolerance n K) hK hmax hbad
  have hcoef := windowCoefficient_pos n K hK
  have hn' : 4*(nonclean G F n).card ≤ Fintype.card W*d^(n+3) := by
    unfold badTolerance at hn
    nlinarith
  have hs := simple_paths_lower G n d hd hmin
  have hcover : (univ : Finset (Path G (n+3))) ⊆ cleanPaths G F n ∪ nonclean G F n := by
    intro p _
    by_cases hp : Clean G F n p
    · exact mem_union_left _ ((mem_cleanPaths G F n p).mpr hp)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hp⟩)
  have htotal := (card_le_card hcover).trans (card_union_le _ _)
  rw [card_univ] at htotal
  omega

/-- Simultaneously fixed thresholds and cutoff, before ANY host is chosen.
This is the ONLY use of the explicit bad-path-library parameter here. -/
theorem clean_source (library : EnvelopeBadPathLibrary)
    {V : Type} [Fintype V] (B : SimpleGraph V) (σ : B.Coloring Bool)
    (hedge : ∃ x y, B.Adj x y) (n K : ℕ) (hK : 1 ≤ K) :
    ∃ F : ℕ → ℕ, ∃ D : ℕ, 1 ≤ D ∧ F 1 = 1 ∧ (∀ i, 0 < F i) ∧
      ∀ (W : Type) [Fintype W] [Nonempty W] (G : SimpleGraph W)
        (d : ℕ), D ≤ d → (∀ v, d ≤ G.degree v) → (∀ v, G.degree v ≤ K*d) →
        G.IsBipartite → (envelope σ n).Free G →
        Fintype.card W*d^(n+3) ≤ 2*(cleanPaths G F n).card := by
  obtain ⟨F,D,hD,hF,hpos,hlib⟩ := library V B σ hedge n K (badTolerance n K) hK (badTolerance_pos n K hK)
  refine ⟨F,max D (4*(n+4)^2),le_trans hD (le_max_left _ _),hF,hpos,?_⟩
  intro W _ _ G d hd hmin hmax hb hf
  apply clean_paths_lower G F n K d hK ((le_max_right _ _).trans hd) hmin hmax
  intro j hj hjn
  exact (hlib W G d ((le_max_left _ _).trans hd) hmin hmax hb hf j hj hjn).le

end Erdos571.SplitApex.Open
