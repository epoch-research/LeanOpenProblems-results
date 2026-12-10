import Submission.ThreePairPolynomial

/-! Homogeneous, specialization-safe composition of the three-pair decoder.
This packages two layers as fixed integer polynomials in 72 scalar inputs
(the 36 leaf sites); arbitrary coincidences among leaf labels are permitted. -/

namespace Erdos104.ThreePairPoly
noncomputable section
open MvPolynomial Finset

variable {R S I : Type*} [CommRing R] [CommRing S] [Fintype I]

/-- Homogeneous evaluation to total degree `d` with common denominator `h`. -/
def homValue (p : MvPolynomial I ℤ) (d : ℕ) (h : R) (x : I → R) : R :=
  ∑ e ∈ p.support, ((p.coeff e : ℤ) : R) * h^(d-∑ i, e i) * ∏ i, x i ^ e i

theorem map_homValue (φ : R →+* S) (p : MvPolynomial I ℤ) (d : ℕ) (h : R) (x : I → R) :
    φ (homValue p d h x) = homValue p d (φ h) (φ ∘ x) := by
  simp only [homValue,map_sum,map_prod,map_mul,map_pow,map_intCast,Function.comp_apply]

theorem homValue_scaled (p : MvPolynomial I ℤ) (d : ℕ) (hd : p.totalDegree ≤ d) (h : R) (x : I → R) :
    homValue p d h (fun i => h*x i) = h^d * eval₂ (Int.castRingHom R) x p := by
  classical
  rw [homValue, eval₂_eq', mul_sum]
  apply sum_congr rfl
  intro e he
  have hle := (le_totalDegree he).trans hd
  rw [Finsupp.sum_fintype e (fun _ n => n) (by simp)] at hle
  have hc : (Int.castRingHom R) (p.coeff e) = ((p.coeff e : ℤ) : R) := rfl
  simp only [hc,mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum]
  calc _ = ((p.coeff e : ℤ) : R)*(h^(d-∑i,e i) * h^(∑i, e i))*(∏i,x i^e i) := by ring
       _ = _ := by rw [← pow_add, Nat.sub_add_cancel hle]; ring

/-- Six internal slots in the depth-two tree. -/
abbrev Slot := Fin 3 × Bool
abbrev Leaf := Slot × Key
abbrev DeepPoly := MvPolynomial Leaf ℤ

def child (P : Fin 3 → Peers R) : Slot → Pt R
  | (i,false) => (P i).j
  | (i,true) => (P i).k

def slot (k : Key) : Slot := (k.1,k.2.1)
def whichPart (k : Key) : Part := if k.2.2 then .w else .z

def bound := (polys .z).totalDegree + (polys .w).totalDegree + (polys .den).totalDegree

theorem le_bound (v : Part) : (polys v).totalDegree ≤ bound := by
  cases v <;> dsimp only [bound] <;> omega

def common (u : Slot → Part → R) := ∏ b, u b .den

def lifted (u : Slot → Part → R) (k : Key) :=
  (∏ b ∈ univ.erase (slot k), u b .den) * u (slot k) (whichPart k)

def deep (u : Slot → Part → R) (v : Part) := homValue (polys v) bound (common u) (lifted u)

/-- The depth-two polynomials are fixed once, before any specialization. -/
def polysTwo (v : Part) : DeepPoly := deep (fun s t => rename (Prod.mk s) (polys t)) v

def fillTwo (P : Slot → Fin 3 → Peers R) : DeepPoly →+* R :=
  eval₂Hom (Int.castRingHom R) fun j => coords (P j.1) j.2

@[simp] theorem map_deep (φ : R →+* S) (u : Slot → Part → R) (v : Part) :
    φ (deep u v) = deep (fun s t => φ (u s t)) v := by
  simp only [deep,map_homValue,lifted,common,Function.comp_def,map_prod,map_mul]
  rfl

@[simp] theorem eval_two (P : Slot → Fin 3 → Peers R) (v : Part) :
    fillTwo P (polysTwo v) = deep (fun s t => fill (P s) (polys t)) v := by
  unfold polysTwo
  rw [map_deep]
  simp only [fillTwo, eval₂Hom_rename,fill, Function.comp_def]

variable {P : Fin 3 → Peers R} {Q : Slot → Fin 3 → Peers R} {c : Slot → Fin 3 → Pt R}

/-- Each internal node is evaluated by its own 3-row circle gate. -/
theorem layer_eq (L : ∀ s, Incidences (Q s) (c s) (child P s)) (v : Part) :
    fillTwo Q (polysTwo v) = (∏ s, fill (Q s) (polys .den)) ^ bound * fill P (polys v) := by
  let u (s : Slot) (t : Part) := fill (Q s) (polys t)
  have hnum (k : Key) : u (slot k) (whichPart k) = coords P k * u (slot k) .den := by
    rcases k with ⟨i,b,e⟩
    cases b <;> cases e
    · exact (L (i,false)).identities.1
    · exact (L (i,false)).identities.2
    · exact (L (i,true)).identities.1
    · exact (L (i,true)).identities.2
  have hl : lifted u = fun i => common u * coords P i := by
    funext i
    rw [lifted,hnum i, mul_comm (coords P i) (u _ .den), ← mul_assoc, prod_erase_mul _ _ (mem_univ _)]
    rfl
  rw [eval_two]
  change homValue _ _ _ (lifted u) = _
  rw [hl, homValue_scaled _ _ (le_bound v)]
  rfl

/-- Both output identities are valid on the entire two-layer incidence locus,
including degeneracies, over any commutative ring. -/
theorem depthTwo_identities {q : Fin 3 → Pt R} {p : Pt R}
    (L₀ : Incidences P q p) (L₁ : ∀ s, Incidences (Q s) (c s) (child P s)) :
    fillTwo Q (polysTwo .z) = p.z * fillTwo Q (polysTwo .den) ∧
    fillTwo Q (polysTwo .w) = p.w * fillTwo Q (polysTwo .den) := by
  simp only [layer_eq L₁,L₀.identities.1,L₀.identities.2]
  exact ⟨by ring,by ring⟩

section Nonzero
variable {K : Type*} [Field K]
variable {P : Fin 3 → Peers K} {Q : Slot → Fin 3 → Peers K} {c : Slot → Fin 3 → Pt K}
variable {q : Fin 3 → Pt K} {p : Pt K}

theorem depthTwo_den_ne (L₀ : Incidences P q p) (L₁ : ∀ s, Incidences (Q s) (c s) (child P s))
    (G₀ : Good P q) (G₁ : ∀ s, Good (Q s) (c s)) : fillTwo Q (polysTwo .den) ≠ 0 := by
  rw [layer_eq L₁]
  exact mul_ne_zero (pow_ne_zero _ (prod_ne_zero_iff.mpr fun i _ => (G₁ i).den_ne (L₁ i))) (G₀.den_ne L₀)

/-- Nondegenerate at all seven gates at the same specialization. -/
theorem depthTwo_decode (L₀ : Incidences P q p) (L₁ : ∀ s, Incidences (Q s) (c s) (child P s))
    (G₀ : Good P q) (G₁ : ∀ s, Good (Q s) (c s)) :
    p.z = fillTwo Q (polysTwo .z) / fillTwo Q (polysTwo .den) ∧
      p.w = fillTwo Q (polysTwo .w) / fillTwo Q (polysTwo .den) := by
  have hd := depthTwo_den_ne L₀ L₁ G₀ G₁
  exact ⟨(eq_div_iff hd).2 (depthTwo_identities L₀ L₁).1.symm,
    (eq_div_iff hd).2 (depthTwo_identities L₀ L₁).2.symm⟩

end Nonzero
end
end Erdos104.ThreePairPoly
