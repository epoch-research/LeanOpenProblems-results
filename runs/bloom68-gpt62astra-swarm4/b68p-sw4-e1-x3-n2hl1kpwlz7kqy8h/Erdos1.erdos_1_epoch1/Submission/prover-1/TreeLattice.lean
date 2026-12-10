import Submission.WalkGadget

/-! # A lattice from integer masses on a stopped binary walk

The parameters are the mass `r` at the root and the mass `u i` sent to the plus child
at each vertex. We impose zero failed mass and keep the outgoing differences.
-/

open Matrix Finset

namespace Erdos1.Walk.Tree

def Site : Tree → Type
  | .leaf _ => Empty
  | .split a b => Unit ⊕ (a.Site ⊕ b.Site)

instance siteFintype : (t : Tree) → Fintype t.Site
  | .leaf _ => inferInstanceAs (Fintype Empty)
  | .split a b =>
    letI := siteFintype a
    letI := siteFintype b
    inferInstanceAs (Fintype (Unit ⊕ (a.Site ⊕ b.Site)))

instance siteDecidableEq : (t : Tree) → DecidableEq t.Site
  | .leaf _ => inferInstanceAs (DecidableEq Empty)
  | .split a b =>
    letI := siteDecidableEq a
    letI := siteDecidableEq b
    inferInstanceAs (DecidableEq (Unit ⊕ (a.Site ⊕ b.Site)))

def joinSites {a b : Tree} {K : Type*} (h : K) (v : a.Site → K) (w : b.Site → K) :
    (split a b).Site → K := Sum.elim (fun _ => h) (Sum.elim v w)

private abbrev root {a b : Tree} : (split a b).Site := Sum.inl ()
private abbrev pos {a b : Tree} (i : a.Site) : (split a b).Site := Sum.inr (.inl i)
private abbrev neg {a b : Tree} (i : b.Site) : (split a b).Site := Sum.inr (.inr i)

def failCoeff : Tree → ℤ
  | .leaf b => if b then 0 else 1
  | .split _ b => b.failCoeff

def failRow : (t : Tree) → t.Site → ℤ
  | .leaf _ => 0
  | .split a b => joinSites (a.failCoeff-b.failCoeff) a.failRow b.failRow

def rootCol : (t : Tree) → t.Site → ℤ
  | .leaf _ => 0
  | .split a b => joinSites (-1) (0 : a.Site → ℤ) b.rootCol

def diffMatrix : (t : Tree) → Matrix t.Site t.Site ℤ
  | .leaf _ => 0
  | .split a b => fromBlocks (fun _ _ : Unit => 2) 0
      (fun i _ => Sum.elim a.rootCol (-b.rootCol) i)
      (fromBlocks a.diffMatrix 0 0 b.diffMatrix)

section Flows
variable {K : Type*} [CommRing K]

def diffs (t : Tree) (r : K) (u : t.Site → K) : t.Site → K :=
  r • (fun i => (t.rootCol i : K)) + (t.diffMatrix.map (fun n => (n : K))) *ᵥ u

def failed (t : Tree) (r : K) (u : t.Site → K) : K :=
  (t.failCoeff : K)*r + (fun i => (t.failRow i : K)) ⬝ᵥ u

private theorem sum_sites {K : Type*} [AddCommMonoid K] {a b : Tree}
    (v : (split a b).Site → K) :
    ∑ i, v i = v root + ((∑ i, v (pos i)) + (∑ i, v (neg i))) := by
  exact (Fintype.sum_sum_type (α₁ := Unit) (α₂ := a.Site ⊕ b.Site) v).trans
    (congrArg₂ (· + ·) (Fintype.sum_unique _) (Fintype.sum_sum_type _))

private theorem diffs_apply (t : Tree) (r : K) (u : t.Site → K) (i : t.Site) :
    t.diffs r u i = r * (t.rootCol i : K) + ∑ j, (t.diffMatrix i j : K)*u j := rfl

private theorem failed_split (a b : Tree) (r : K) (u : (split a b).Site → K) :
    (split a b).failed r u = a.failed (u root) (u ∘ pos) + b.failed (r-u root) (u ∘ neg) := by
  simp [failed, dotProduct, sum_sites, failCoeff, failRow, joinSites, root, pos, neg,
    Function.comp_apply]
  ring

private theorem diffs_split (a b : Tree) (r : K) (u : (split a b).Site → K) :
    (split a b).diffs r u = joinSites (2*u root-r)
       (a.diffs (u root) (u ∘ pos)) (b.diffs (r-u root) (u ∘ neg)) := by
  funext i
  rw [diffs_apply, sum_sites]
  rcases (i : Unit ⊕ (a.Site ⊕ b.Site)) with (_ | (i | i)) <;>
    simp [diffs_apply, diffMatrix, fromBlocks, rootCol, joinSites, root, pos, neg,
      Function.comp_apply] <;> ring

end Flows

def restrictedMatrix (t : Tree) : Matrix t.Site t.Site ℤ :=
  t.diffMatrix - vecMulVec t.rootCol t.failRow

private theorem det_diffMatrix (t : Tree) :
    t.diffMatrix.det = (2 : ℤ) ^ Fintype.card t.Site := by
  induction t with
  | leaf b =>
    change (0 : Matrix Empty Empty ℤ).det = 2 ^ Fintype.card Empty
    simp
  | split a b ha hb =>
    change (fromBlocks (fun _ _ : Unit => (2 : ℤ)) 0 _
      (fromBlocks a.diffMatrix 0 0 b.diffMatrix)).det =
        2 ^ Fintype.card (Unit ⊕ (a.Site ⊕ b.Site))
    erw [det_fromBlocks_zero₁₂, det_fromBlocks_zero₁₂, det_unique, ha, hb]
    simp [pow_add]

private theorem fair_controls (t : Tree) (r : ℚ) :
    ∃ u : t.Site → ℚ, t.diffs r u = 0 ∧ t.failed r u = r*(1-t.successProb) := by
  induction t generalizing r with
  | leaf b =>
    refine ⟨0, (funext fun i => nomatch (i : Empty)), ?_⟩
    cases b <;> simp [failed, failCoeff, successProb]
  | split a b ha hb =>
    obtain ⟨x, hx, fx⟩ := ha (r/2)
    obtain ⟨y, hy, fy⟩ := hb (r/2)
    let u := joinSites (r/2) x y
    have u0 : u root = r/2 := rfl
    have up : u ∘ pos = x := rfl
    have um : u ∘ neg = y := rfl
    have hhalf : r - r/2 = r/2 := by ring
    refine ⟨u, ?_, ?_⟩
    · rw [diffs_split, u0, up, um, hhalf, hx, hy, show 2*(r/2)-r = 0 by ring]
      funext i
      rcases (i : Unit ⊕ (a.Site ⊕ b.Site)) with _ | (i | i) <;> rfl
    · rw [failed_split, u0, up, um, hhalf, fx, fy, successProb]
      ring

private theorem failCoeff_of_goodAt {t : Tree} {h : ℤ} (hg : t.GoodAt h) (hp : 0 < h) :
    t.failCoeff = 1 := by
  induction t generalizing h with
  | leaf b => cases b with
              | false => rfl
              | true => have hh : h=0 := hg rfl; omega
  | split a b _ hb => exact hb hg.2 (by omega)

/-- Fair controls of unit root mass yield the rank-one determinant factor. -/
theorem det_restrictedMatrix {t : Tree} (hf : t.failCoeff = 1) :
    (t.restrictedMatrix.det : ℚ) = (2 : ℚ)^Fintype.card t.Site * (1-t.successProb) := by
  let D := t.diffMatrix.map fun z => (z : ℚ)
  let c : t.Site → ℚ := fun i => (t.rootCol i : ℚ)
  let l : t.Site → ℚ := fun i => (t.failRow i : ℚ)
  obtain ⟨v, hv, hfail⟩ := t.fair_controls 1
  change (1 : ℚ) • c + D *ᵥ v = 0 at hv
  rw [one_smul] at hv
  have hdv : D *ᵥ v = -c := eq_neg_of_add_eq_zero_right hv
  have hlv : 1 + l ⬝ᵥ v = 1 - t.successProb := by simpa [failed, hf, l] using hfail
  have hd : D.det = (2 : ℚ)^Fintype.card t.Site := by
    show (t.diffMatrix.map (fun z => (z : ℚ))).det = _
    rw [← Int.cast_det, det_diffMatrix]
    norm_num
  have hfac : t.restrictedMatrix.map (fun z => (z : ℚ)) = D * (1 + vecMulVec v l) := by
    rw [Matrix.mul_add, Matrix.mul_one, mul_vecMulVec, hdv]
    ext i j
    simp [restrictedMatrix, D, c, l, sub_eq_add_neg, vecMulVec_apply]
  rw [Int.cast_det, hfac, det_mul, vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow,
    hd, hlv]

private theorem ternary_flow_facts (t : Tree) (h r : ℤ) (u : t.Site → ℤ)
    (hg : t.GoodAt h) (hx : ∀ i, |t.diffs r u i| ≤ 1) :
    (0 ≤ r → 0 ≤ t.failed r u) ∧ (r ≤ 0 → t.failed r u ≤ 0) ∧
    (r = 0 → t.diffs r u = 0) ∧ (t.failed r u = 0 → (∑ i, t.diffs r u i) = h*r) := by
  induction t generalizing h r with
  | leaf ok =>
    have hz : (leaf ok).diffs r u = 0 := funext fun i => nomatch (i : Empty)
    cases ok with
    | false => simp [hz, failed, failCoeff, failRow]; exact Or.inr
    | true => have hh : h=0 := hg rfl; simp [hz, failed, failCoeff, failRow, hh]
  | split a b ia ib =>
    rw [diffs_split] at hx
    have hroot : |2*(u root)-r| ≤ 1 := hx root
    obtain ⟨hl, hu⟩ := abs_le.mp hroot
    obtain ⟨pa, ma, za, sa⟩ := ia (h-1) (u root) (u ∘ pos) hg.1 (fun i => hx (pos i))
    obtain ⟨pb, mb, zb, sb⟩ := ib (h+1) (r-u root) (u ∘ neg) hg.2 (fun i => hx (neg i))
    rw [failed_split, diffs_split]
    refine ⟨fun hr => add_nonneg (pa (by omega)) (pb (by omega)),
      fun hr => add_nonpos (ma (by omega)) (mb (by omega)), ?_, ?_⟩
    · intro hr
      rw [za (by omega), zb (by omega), show 2*(u root)-r = 0 by omega]
      funext i
      rcases (i : Unit ⊕ (a.Site ⊕ b.Site)) with _ | (i | i) <;> rfl
    · intro hf
      have hfa : a.failed (u root) (u ∘ pos) = 0 := by
        rcases le_total (0 : ℤ) r with hr | hr
        · have := pa (by omega); have := pb (by omega); omega
        · have := ma (by omega); have := mb (by omega); omega
      have hfb : b.failed (r-u root) (u ∘ neg) = 0 := by omega
      rw [sum_sites]
      change 2*(u root)-r + ((∑ i, a.diffs (u root) (u ∘ pos) i) +
        (∑ i, b.diffs (r-u root) (u ∘ neg) i)) = h*r
      rw [sa hfa, sb hfb]
      ring

theorem restrictedMatrix_excludes {t : Tree} (hg : t.GoodAt 2) (w : t.Site → ℤ)
    (hx : ∀ i, |(t.restrictedMatrix *ᵥ w) i| ≤ 1) (hs : |∑ i, (t.restrictedMatrix *ᵥ w) i| ≤ 1) :
    t.restrictedMatrix *ᵥ w = 0 := by
  let r := -(t.failRow ⬝ᵥ w)
  have hf : t.failed r w = 0 := by simp [failed, r, failCoeff_of_goodAt hg (by decide)]
  have hw : t.diffs r w = t.restrictedMatrix *ᵥ w := by
    rw [restrictedMatrix, sub_mulVec, vecMulVec_mulVec]
    funext i
    simp [diffs, r, sub_eq_add_neg, add_comm, mul_comm]
  rw [← hw] at hx hs ⊢
  obtain ⟨_, _, hz, hsum⟩ := t.ternary_flow_facts 2 r w hg hx
  rw [hsum hf, abs_le] at hs
  exact hz (by omega)

end Erdos1.Walk.Tree

namespace Erdos1.Lattice
open Walk.Tree

theorem small_walk_lattice (R : ℕ) :
    ∃ (s : ℕ) (A : Matrix (Fin s) (Fin s) ℤ),
      A.det ≠ 0 ∧ R * A.det.natAbs < 2^s ∧
      ∀ w : Fin s → ℤ, (∀ i, |(A *ᵥ w) i| ≤ 1) → |∑ i, (A *ᵥ w) i| ≤ 1 → A *ᵥ w = 0 := by
  obtain ⟨t, hg, hp, hR⟩ := exists_good_tree R
  let s := Fintype.card t.Site
  let e : Fin s ≃ t.Site := (Fintype.equivFin t.Site).symm
  let A := t.restrictedMatrix.submatrix e e
  have hA : A.det = t.restrictedMatrix.det := det_submatrix_equiv_self e _
  have hd : (A.det : ℚ) = (2 : ℚ)^s * (1-t.successProb) := by
    rw [hA]
    exact det_restrictedMatrix (failCoeff_of_goodAt hg (by decide))
  have hpos : 0 < A.det := by
    have h : (0 : ℚ) < A.det := by rw [hd]; positivity
    exact_mod_cast h
  refine ⟨s, A, hpos.ne', ?_, ?_⟩
  · have ha : (A.det.natAbs : ℚ) = (A.det : ℚ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hpos.le]
    have hb : (R : ℚ) * A.det.natAbs < (2 : ℚ)^s := calc
      _ = (2 : ℚ)^s * ((R : ℚ)*(1-t.successProb)) := by rw [ha, hd]; ring
      _ < (2 : ℚ)^s * 1 := mul_lt_mul_of_pos_left hR (by positivity)
      _ = _ := mul_one _
    exact_mod_cast hb
  · intro w hx hs
    let u := w ∘ e.symm
    have he : A *ᵥ w = (t.restrictedMatrix *ᵥ u) ∘ e :=
      submatrix_mulVec_equiv t.restrictedMatrix w e e
    rw [he] at hx hs ⊢
    have hx' (i) : |(t.restrictedMatrix *ᵥ u) i| ≤ 1 := by
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hx (e.symm i)
    have hs' : |∑ i, (t.restrictedMatrix *ᵥ u) i| ≤ 1 := by
      simpa only [Function.comp_apply, e.sum_comp] using hs
    rw [restrictedMatrix_excludes hg u hx' hs']
    rfl

end Erdos1.Lattice
