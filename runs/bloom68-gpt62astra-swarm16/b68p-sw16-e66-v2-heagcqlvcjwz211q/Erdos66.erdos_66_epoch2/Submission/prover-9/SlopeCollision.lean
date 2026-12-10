import Submission.RootTag
import Submission.RadicalMultiplier

/-! # Reduced lattice directions control duplicate parabola colors -/

noncomputable section
open scoped Classical

namespace Erdos66.SlopeCollision
open Finset RootTag RadicalLattice

variable {F : Type*} [Field F] {I K : Type*}

/-- A collection of scalar offsets that are rarely monochromatic on symmetric translates. -/
def Rare (H : F → K) (Γ : Finset F) (D : ℕ) : Prop :=
  ∀ c e : F, e ≠ 0 → (Γ.filter fun t => H (c+e*t) = H (c-e*t)).card ≤ D

/-- For a nonzero discriminant admitting even a single root on this scale, the
necessary factorization can be read off using just the cleared direction equation. -/
theorem factor_discriminant {a b s u v z ν L β : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hs : s ≠ 0) (hL : L ≠ 0) (hν : ν ≠ 0)
    (hsum : a + b = s) (hβ : a*β^2 = L^2*ν*b) (hzero : s*v-u^2 ≠ 0)
    (hz : IsRoot a b u v z) : ∃ g : F, g ≠ 0 ∧ s*v-u^2=ν*g^2 := by
  have hz' := (root_iff ha hb hs hsum).mp hz
  have hβ' : β ≠ 0 := by
    intro heq
    rw [heq, zero_pow (by decide),mul_zero] at hβ
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hL) hν) hb hβ.symm
  have hsz : s*z-u ≠ 0 := by
    intro heq
    rw [heq,zero_pow (by decide),mul_zero] at hz'
    exact mul_ne_zero hb hzero hz'.symm
  refine ⟨L*(s*z-u)/β, div_ne_zero (mul_ne_zero hL hsz) hβ', ?_⟩
  field_simp
  apply mul_left_cancel₀ hb
  linear_combination (s*z-u)^2 * hβ - β^2 * hz'

/-- One fixed curvature-sum fibre and one square class: at most `D` labels have a
normalized-color collision. The hypotheses on `β` are satisfied simultaneously by
`RadicalLattice.red_dirMul_sq`. -/
theorem card_collision_fixed (P : Finset I) (A B β : I → F) (H : F → K)
    (Γ : Finset F) (D : ℕ) (hrare : Rare H Γ D) (s u v ν L : F) (hs : s ≠ 0)
    (hν : ν ≠ 0) (hL : L ≠ 0) (hall : ∀ i ∈ P, A i ≠ 0 ∧ B i ≠ 0 ∧ A i+B i=s)
    (hinj : Set.InjOn A P) (hβ : ∀ i ∈ P, A i*(β i)^2=L^2*ν*B i) (hbmem : ∀ i ∈ P, β i ∈ Γ) :
    (P.filter (fun i => Collision H (A i) (B i) u v)).card ≤ D := by
  classical
  let bad := P.filter (fun i => Collision H (A i) (B i) u v)
  by_cases hn : bad.Nonempty
  · obtain ⟨i, hi⟩ := hn
    obtain ⟨hip,hcol⟩ := mem_filter.mp hi
    obtain ⟨ha,hb,hi'⟩ := hall i hip
    have hzero : s*v-u^2 ≠ 0 := fun h => not_collision_zero ha hb hs hi' h hcol
    obtain ⟨z,w,hz,hw,hnw,hcolors⟩ := hcol
    obtain ⟨g,hg,hg'⟩ := factor_discriminant ha hb hs hL hν hi' (hβ i hip) hzero hz
    let e := g / s / L
    have he : e ≠ 0 := div_ne_zero (div_ne_zero hg hs) hL
    have hroot {j : I} (hj : j ∈ bad) : ∃ t, A j*t^2=ν*B j ∧
        H (u/s+(g/s)*t) = H (u/s-(g/s)*t) := by
      obtain ⟨hjp,hc⟩ := mem_filter.mp hj
      exact collision_witness (hall j hjp).1 (hall j hjp).2.1 hs (hall j hjp).2.2 hg hg' hc
    let lines := Γ.filter (fun t => H (u/s+e*t)=H (u/s-e*t))
    have hmap {j} (hj : j ∈ bad) : β j ∈ lines := by
      obtain ⟨t,ht,ht'⟩ := hroot hj
      have hjp := (mem_filter.mp hj).1
      have ha := (hall j hjp).1
      have ht2 : (β j)^2 = (L*t)^2 := by
        apply mul_left_cancel₀ ha
        linear_combination (hβ j hjp) - L^2*ht
      have hscaled : e*(L*t)=g/s*t := by dsimp [e]; field_simp
      refine mem_filter.mpr ⟨hbmem _ hjp, ?_⟩
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht2 with hval|hval
      · rwa [hval, hscaled]
      · rwa [hval,mul_neg,hscaled, ← sub_eq_add_neg,sub_neg_eq_add, eq_comm]
    have hInj : Set.InjOn β bad := by
      intro j h₁ k h₂ h₃
      have hjp := (mem_filter.mp h₁).1
      have hkp := (mem_filter.mp h₂).1
      have hrel {j : I} (hj : j ∈ P) : A j*(β j/L)^2=ν*B j := by
        field_simp
        linear_combination hβ j hj
      exact hinj hjp hkp (scale_inj hs hν (hall _ hjp).2.2 (hall _ hkp).2.2 (hrel hjp) (h₃ ▸ hrel hkp))
    exact (Finset.card_le_card_of_injOn β (fun _ h => hmap h) hInj).trans (hrare _ _ he)
  · simp only [Finset.not_nonempty_iff_eq_empty] at hn
    change bad.card ≤ D
    simp [hn]

/-- Sum the collision estimate over the finitely many twists. In applications `V`
has at most two members, with the twist assigned by the signs of the two labels. -/
theorem card_collision_le (P : Finset I) (A B β ν : I → F) (H : F → K)
    (Γ V : Finset F) (D : ℕ) (hrare : Rare H Γ D) (s u v L : F) (hs : s ≠ 0)
    (hL : L ≠ 0) (hn0 : 0 ∉ V) (hv : ∀ i ∈ P, ν i ∈ V)
    (hall : ∀ i ∈ P, A i ≠ 0 ∧ B i ≠ 0 ∧ A i+B i=s)
    (hinj : Set.InjOn A P) (hβ : ∀ i ∈ P, A i*(β i)^2=L^2*ν i*B i) (hbmem : ∀ i ∈ P, β i ∈ Γ) :
    (P.filter (fun i => Collision H (A i) (B i) u v)).card ≤ V.card * D := by
  classical
  let bad := P.filter (fun i => Collision H (A i) (B i) u v)
  have hV : ∀ i ∈ bad, ν i ∈ V := fun i hi => hv i (mem_filter.mp hi).1
  rw [show (P.filter (fun i => Collision H (A i) (B i) u v)) = bad from rfl,
    Finset.card_eq_sum_card_fiberwise hV]
  calc
    _ ≤ ∑ _ ∈ V, D := Finset.sum_le_sum fun c hc => by
      let P' := P.filter (fun i => ν i=c)
      have sub : P' ⊆ P := filter_subset _ _
      have hC : c ≠ 0 := fun h => hn0 (h ▸ hc)
      have hz := card_collision_fixed P' A B β H Γ D hrare s u v c L hs hC hL
        (fun i hi => hall i (sub hi)) (hinj.mono (show (P' : Set I) ⊆ P from sub))
        (fun i hi => by rw [←(mem_filter.mp hi).2]; exact hβ i (sub hi))
        (fun i hi => hbmem i (sub hi))
      simpa only [bad,P', Finset.filter_filter, and_comm] using hz
    _ = _ := by simp

/-- Version directly usable with the square-root direction lattice. -/
theorem reduced_card_collision_le {p : ℕ} [Fact p.Prime] [Fintype I] [DecidableEq I]
    (P : Finset I) (a b ν : I → ℕ) (φ : dirOrder a b ν →+* ZMod p) (H : ZMod p → K) (D : ℕ)
    (hrare : Rare H (univ.image (fun i => φ (dirMul a b ν i))) D)
    (V : Finset (ZMod p)) (hV : 0 ∉ V) (hc : ∀ i ∈ P, (ν i : ZMod p) ∈ V)
    (s u v : ZMod p) (hs : s ≠ 0) (hL : ((∏ j, a j : ℕ) : ZMod p) ≠ 0)
    (hall : ∀ i ∈ P, (a i : ZMod p) ≠ 0 ∧ (b i : ZMod p) ≠ 0 ∧ (a i : ZMod p)+b i=s)
    (hinj : Set.InjOn (fun i => (a i : ZMod p)) P) :
    (P.filter (fun i => Collision H (a i) (b i) u v)).card ≤ V.card * D := by
  classical
  apply card_collision_le P _ _ (fun i => φ (dirMul a b ν i)) (fun i => (ν i : ZMod p))
    H _ V D hrare s u v (∏ j, a j : ℕ) hs hL hV hc hall hinj
  · intro i _
    simpa only [mul_comm (a i : ZMod p)] using red_dirMul_sq a b ν p φ i
  · intro i _
    exact mem_image_of_mem _ (mem_univ i)

/-- The integer twist is independent of `p` on a residue class with one prescribed
sign word. Only the two values `1` and `ρ` are ever used. -/
def twist (positive : I → Bool) (ρ : ℕ) (ij : I × I) : ℕ :=
  if positive ij.1 = positive ij.2 then 1 else ρ

theorem twist_mem (positive : I → Bool) (ρ : ℕ) (ij : I × I) {A : Type*} [Semiring A]
    [DecidableEq A] : (twist positive ρ ij : A) ∈ ({1, (ρ : A)} : Finset A) := by
  unfold twist
  split <;> simp

/-- All the radicands for all ordered pairs are simultaneously square at every
prime with the chosen signs. An appended negative-sign label may provide `ρ`. -/
theorem twist_good {p : ℕ} [Fact p.Prime] (val : I → ℕ) (positive : I → Bool)
    (ρ : ℕ) (hρ : legendreSym p ρ = -1)
    (hval : ∀ i, legendreSym p (val i) = (if positive i then 1 else -1)) :
    ∀ ij : I × I, IsSquare ((dirRad (fun ij : I×I => val ij.1) (fun ij => val ij.2)
        (twist positive ρ) ij : ℕ) : ZMod p) := by
  intro ⟨i,j⟩
  let n := dirRad (fun ij : I×I => val ij.1) (fun ij => val ij.2) (twist positive ρ) (i,j)
  have hχ : legendreSym p n = 1 := by
    dsimp only [n,dirRad,twist]
    rw [Nat.cast_mul,Nat.cast_mul,legendreSym.mul,legendreSym.mul,hval i,hval j]
    cases hi : positive i <;> cases hj : positive j <;> simp [hρ, legendreSym.at_one]
  have hn : (n : ZMod p) ≠ 0 := by
    intro h
    have h' : ((n : ℤ) : ZMod p) = 0 := by simpa using h
    rw [legendreSym, h', quadraticChar_zero] at hχ
    exact zero_ne_one hχ
  exact (legendreSym.eq_one_iff' p hn).mp hχ

/-- Degree and reduction data for all ordered pairs in one sign word. -/
theorem signed_lattice_model [Finite I] (val : I → ℕ) (positive : I → Bool) (ρ : ℕ) :
    let a (ij : I × I) := val ij.1
    let b (ij : I × I) := val ij.2
    let ν := twist positive ρ
    ∃ l : ℕ, 0 < l ∧ ∃ basis : Module.Basis (Fin l) ℤ (dirOrder a b ν), ∃ C : ℤ, 0 < C ∧
      ∀ p : ℕ, ∀ hp : p.Prime, @legendreSym p ⟨hp⟩ ρ = -1 →
        (∀ i, @legendreSym p ⟨hp⟩ (val i) = if positive i then 1 else -1) →
        ∃ φ : dirOrder a b ν →+* ZMod p, Function.Surjective (coordRed basis φ) ∧
          ∀ v : Fin l → ℤ, v ≠ 0 → coordRed basis φ v = 0 →
            ∀ H : ℤ, 0 ≤ H → (∀ i, |v i| ≤ H) → (p : ℤ) ≤ C * H^l := by
  classical
  let a (ij : I×I) := val ij.1
  let b (ij : I×I) := val ij.2
  let ν := twist positive ρ
  obtain ⟨l,hl,B,C,hC,h⟩ := root_lattice_model
    (fun ij => (dirRad a b ν ij : ℤ)) (dirRoot a b ν) (fun ij => by
      simpa only [Int.cast_natCast] using dirRoot_sq a b ν ij)
  refine ⟨l,hl,B,C,hC,?_⟩
  intro p hp hρ hval
  have : Fact p.Prime := ⟨hp⟩
  apply h p hp
  simpa only [Int.cast_natCast] using twist_good val positive ρ hρ hval

end Erdos66.SlopeCollision
