import Mathlib

/-! Finite lemmas for private curvature primes. The asymptotic theorem is in `proof.md`.
    There are no uses of a problem statement as an axiom. -/
namespace PrivateCurvature138
open Finset

/-- Eliminating the shared raw slope between two possibly differently labelled equal-h chords. -/
theorem eliminate_chords {ι : Type*} [Fintype ι] (w b b' : ι → ℤ) (l l' D B : ℤ)
    (sep : ∀ v : ι → ℤ, (∀ i, |v i| ≤ B) → (∑ i, w i * v i) = 0 → ∀ i, v i = 0)
    (hb : ∀ i, |l' * b i - l * b' i| ≤ B)
    (hl : ∑ i, w i * b i = l*D) (hl' : ∑ i, w i * b' i = l'*D) :
    ∀ i, l'*b i = l*b' i := by
  have H : (∑ i, w i * (l'*b i-l*b' i)) = 0 := calc
    _ = l'*(∑ i, w i*b i)-l*(∑ i, w i*b' i) := by
      rw [mul_sum,mul_sum,← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
    _ = 0 := by rw [hl,hl'];ring
  exact fun i => sub_eq_zero.mp (sep _ hb H i)

/-- A common denominator-stride can alternatively be obtained as the gcd of *all* chord
    lengths. Proportionality to one reference gives common integral carry increments. -/
theorem common_stride {E ι : Type*} (s : Finset E) (len : E → ℕ) (b : E → ι → ℕ)
    {e₀ : E} (he₀ : e₀ ∈ s) (hlen : ∀ e ∈ s, 0 < len e)
    (prop : ∀ e ∈ s, ∀ i, len e * b e₀ i = len e₀ * b e i) :
    ∃ g : ℕ, 0 < g ∧ ∃ w : ι → ℕ, ∀ e ∈ s, ∃ r : ℕ, 0 < r ∧
      len e = g*r ∧ ∀ i, b e i = r*w i := by
  classical
  let g := s.gcd len
  have hg : 0 < g := Nat.pos_of_ne_zero fun h => (hlen _ he₀).ne' (gcd_eq_zero_iff.mp h _ he₀)
  have dv (i : ι) : len e₀ ∣ g*b e₀ i := by
    have h : len e₀ ∣ s.gcd (fun e => len e * b e₀ i) :=
      dvd_gcd fun e he => ⟨b e i, prop e he i⟩
    simpa [g,Finset.gcd_mul_right] using h
  choose w hw using dv
  refine ⟨g,hg,w,fun e he => ?_⟩
  obtain ⟨r,hr⟩ := gcd_dvd (f:=len) he
  change len e = g*r at hr
  refine ⟨r,Nat.pos_of_ne_zero ?_,hr,fun i => Nat.eq_of_mul_eq_mul_left (hlen _ he₀) ?_⟩
  · rintro rfl; simp at hr;exact (hlen _ he).ne' hr
  · calc
      _ = (g*r)*b e₀ i := by rw [← hr, prop _ he]
      _ = r*(g*b e₀ i) := by ring
      _ = len e₀*(r*w i) := by rw [hw];ring

/-- Realizable zero components do not make the whole velocity vanish: one active large prime
    row already forces strictly positive integer energy, before any modular reduction. -/
theorem energy_positive {ι : Type*} [Fintype ι] (p d : ι → ℕ) (g : ℕ) (u : ι → ℤ)
    (hg : 0 < g) (hu : ∀ i, u i ≡ (g:ℤ)*(d i:ℤ) [ZMOD (p i:ℤ)])
    (active : ∃ i, (p i).Prime ∧ g < p i ∧ ¬ p i ∣ d i) : 0 < ∑ i, u i^2 := by
  obtain ⟨i,hi,hglt,hn⟩ := active
  have hiu : u i ≠ 0 := by
    intro h
    have hh := hu i;rw [h, Int.modEq_comm, Int.modEq_zero_iff_dvd] at hh
    have hnat : p i ∣ g*d i := by exact_mod_cast hh
    exact ((hi.dvd_mul.mp hnat).elim (fun hdiv => (Nat.le_of_dvd hg hdiv).not_gt hglt) hn)
  exact sum_pos' (fun j _ => sq_nonneg _) ⟨i,mem_univ i,sq_pos_of_ne_zero hiu⟩

/-- Canonical representative of an ordinary integer sampled in one CRT row. -/
def row (p a d j : ℤ) := (a+j*d)%p

private theorem in_box {x p u m r : ℤ} (hr : 0 ≤ r) (hrm : r ≤ m)
    (hx : 0 ≤ x ∧ x < p) (hm : 0 ≤ x+m*u ∧ x+m*u < p) :
    0 ≤ x+r*u ∧ x+r*u < p := by
  rcases le_total 0 u with h|h
  · constructor
    · linarith [mul_nonneg hr h]
    · linarith [mul_le_mul_of_nonneg_right hrm h]
  · constructor
    · linarith [mul_le_mul_of_nonpos_right hrm h]
    · linarith [mul_nonpos_of_nonneg_of_nonpos hr h]

/-- All samples of the denominator-stride segment between two endpoints, including in the
    presence of arbitrary skipped (unit-index) representative seams. -/
theorem row_interpolate {p a d j g u m r : ℤ} (hp : 0 < p)
    (hu : u ≡ g*d [ZMOD p]) (hr : 0 ≤ r) (hrm : r ≤ m)
    (hend : row p a d (j+m*g) = row p a d j+m*u) :
    row p a d (j+r*g) = row p a d j+r*u := by
  have bounds (n : ℤ) : 0 ≤ row p a d n ∧ row p a d n < p :=
    ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩
  have hbox := in_box hr hrm (bounds j) (hend ▸ bounds (j+m*g))
  have hc := (Int.mod_modEq (a+j*d) p).add (hu.mul_left r)
  change ((a+(j+r*g)*d)%p) = (a+j*d)%p+r*u
  have hmod : ((a+j*d)%p+r*u)%p = (a+j*d+r*(g*d))%p := hc.eq
  dsimp only [row] at hbox
  rw [Int.emod_eq_of_lt hbox.1 hbox.2] at hmod
  rw [show a+(j+r*g)*d = a+j*d+r*(g*d) by ring,← hmod]

/-- The intermediate hashes really do agree; equality at endpoints suffices even when
    the intermediate times have not yet been shown to be in the same fiber. -/
theorem hash_interpolate {ι : Type*} [Fintype ι] (p a d c u : ι → ℤ) (j m r g : ℤ)
    (hp : ∀ i, 0 < p i) (hu : ∀ i, u i ≡ g*d i [ZMOD p i])
    (hm : 0 < m) (hr : 0 ≤ r) (hrm : r ≤ m)
    (hend : ∀ i, row (p i) (a i) (d i) (j+m*g) = row (p i) (a i) (d i) j+m*u i)
    (hh : (∑ i, c i * row (p i) (a i) (d i) (j+m*g)) = ∑ i, c i * row (p i) (a i) (d i) j) :
    (∑ i, c i * row (p i) (a i) (d i) (j+r*g)) = ∑ i, c i * row (p i) (a i) (d i) j := by
  let H := ∑ i, c i * row (p i) (a i) (d i) j
  let D := ∑ i, c i * u i
  have eqF (n : ℤ) (hn : ∀ i, row (p i) (a i) (d i) (j+n*g) = row (p i) (a i) (d i) j+n*u i) :
      (∑ i, c i * row (p i) (a i) (d i) (j+n*g)) = H+n*D := by
    dsimp [H,D];rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [hn];ring
  rw [eqF m hend] at hh
  change H+m*D = H at hh
  have hz : D = 0 := (mul_eq_zero.mp (show m*D=0 by omega)).resolve_left hm.ne'
  rw [eqF r (fun i => row_interpolate (hp i) (hu i) hr hrm (hend i)),hz,mul_zero,add_zero]

/-- Integer norm on a run; the leading coefficient has no dependence on the label. -/
theorem norm_poly {ι : Type*} [Fintype ι] (x u : ι → ℤ) (r : ℤ) :
    (∑ i, (x i+r*u i)^2) = (∑ i, u i^2)*r^2 + (∑ i, 2*x i*u i)*r + ∑ i, x i^2 := by
  simp only [sum_mul, ← sum_add_distrib];exact sum_congr rfl fun i _ => by ring

/-- Integer and field multiplicity in the same statement. -/
theorem quad_card {F : Type*} [CommRing F] [IsDomain F] [DecidableEq F]
    (S : Finset F) (a b c v : F) (ha : a ≠ 0) :
    (S.filter (fun r => a*r^2+b*r+c=v)).card ≤ 2 := by
  classical
  let T := S.filter (fun r => a*r^2+b*r+c=v)
  by_cases h : 1 < T.card
  · obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp h
    have diff {i l : F} (hi : i ∈ T) (hl : l ∈ T) (hneq : i ≠ l) : a*(i+l)+b=0 := by
      have ei := (mem_filter.mp hi).2
      have el := (mem_filter.mp hl).2
      have eq : (i-l)*(a*(i+l)+b)=0 := by linear_combination ei - el
      exact (mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr hneq)
    have hsub : T ⊆ {x,y} := by
      intro z hz
      by_cases hh : z=x
      · simp [hh]
      have eq : a*(z-y)=0 := by linear_combination diff hz hx hh - diff hx hy hxy
      have hzy := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left ha)
      simp [hzy]
    exact (card_le_card hsub).trans card_le_two
  · change T.card ≤ 2;omega

/-- Three exact readings in *occurrence order* suffice to encode an entire bad-label list. -/
def IsQuad {n : ℕ} (v : Fin n → ℤ) : Prop :=
  ∃ a b c : ℤ, ∀ i, v i = a*(i.val : ℤ)^2+b*i.val+c

def head3 {n : ℕ} (v : Fin n → ℤ) (i : Fin 3) : ℤ :=
  if h : i.val<n then v ⟨i.val,h⟩ else 0

theorem head3_inj {n : ℕ} {v w : Fin n → ℤ} (hv : IsQuad v) (hw : IsQuad w)
    (he : head3 v = head3 w) : v=w := by
  have small (i : Fin n) (hi : i.val<3) : v i=w i := by
    simpa [head3,i.isLt] using congrFun he (⟨i.val,hi⟩ : Fin 3)
  by_cases hn : 3 ≤ n
  · obtain ⟨a,b,c,hv⟩ := hv;obtain ⟨A,B,C,hw⟩ := hw
    have ec (i : ℕ) (h : i<3) : a*(i:ℤ)^2+b*i+c = A*(i:ℤ)^2+B*i+C := by
      have k := small (⟨i,by omega⟩ : Fin n) h
      rwa [hv,hw] at k
    have h₀ := ec 0 (by decide);have h₁ := ec 1 (by decide);have h₂ := ec 2 (by decide)
    norm_num at h₀ h₁ h₂
    have ea : a=A := by omega
    have eb : b=B := by omega
    funext i;rw [hv,hw,ea,eb,h₀]
  · exact funext fun i => small i (by omega)

/-- The restricted dictionary costs at most `(K+1)^(3 * number of labels)`,
    uniform in the separate fiber lengths. -/
theorem restricted_dictionary {ι : Type*} [Fintype ι] (n : ι → ℕ) (K : ℕ)
    (D : Finset (∀ i : ι, Fin (n i) → Fin (K+1)))
    (hD : ∀ v ∈ D, ∀ i, IsQuad (fun j => ((v i j).val:ℤ))) :
    D.card ≤ (K+1)^(3*Fintype.card ι) := by
  classical
  let enc (v : ∀ i : ι, Fin (n i) → Fin (K+1)) (i : ι) (r : Fin 3) : Fin (K+1) :=
    if h : r.val<n i then v i ⟨r.val,h⟩ else 0
  have hinj : Set.InjOn enc (D : Set _) := by
    intro v hv w hw he
    funext i j
    have hh : head3 (fun s => ((v i s).val:ℤ)) = head3 (fun s => ((w i s).val:ℤ)) := by
      funext r
      have hvr := congrArg (fun f : ι → Fin 3 → Fin (K+1) => ((f i r).val:ℤ)) he
      dsimp only [enc] at hvr
      by_cases h : r.val<n i
      · simpa [head3,h] using hvr
      · simp [head3,h]
    have hij := congrFun (head3_inj (hD v hv i) (hD w hw i) hh) j
    exact Fin.ext (by exact_mod_cast hij)
  have H := card_le_card_of_injOn (t:=univ) enc (by simp [Set.MapsTo]) hinj
  simpa [Fintype.card_fun,pow_mul] using H

end PrivateCurvature138
#print axioms PrivateCurvature138.hash_interpolate
#print axioms PrivateCurvature138.quad_card
#print axioms PrivateCurvature138.restricted_dictionary
#print axioms PrivateCurvature138.eliminate_chords
#print axioms PrivateCurvature138.common_stride
#print axioms PrivateCurvature138.energy_positive
