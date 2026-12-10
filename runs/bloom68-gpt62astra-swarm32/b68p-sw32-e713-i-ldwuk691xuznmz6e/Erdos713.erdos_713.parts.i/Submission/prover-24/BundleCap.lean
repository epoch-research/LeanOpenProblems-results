import Submission.WQuotTail
import Submission.BundleExtraction

/-!
# Fine cap on the off-diagonal wedge mass

The residual and dense-lift inputs are kept separate. In particular the size of the
macro lists is chosen *after* the desired residual error and before using the
vanishing clean-incidence density. All quantifiers in the cap theorem are uniform
across graphs on `Fin n` for each fixed scale.
-/

open Finset SimpleGraph Filter
open scoped Classical
noncomputable section

namespace Erdos713.BundleCap

open Erdos713.QuotTail Erdos713.Bundles
variable {V : Type*} [Fintype V]

/-- Right-oriented common-root list, so its size is the `coIn` used by the quotient. -/
def roots (G : SimpleGraph V) (x y : V) : Finset V :=
  univ.filter fun a ↦ G.Adj x a ∧ G.Adj y a

@[simp] lemma mem_roots {G : SimpleGraph V} {x y a : V} : a ∈ roots G x y ↔ G.Adj x a ∧ G.Adj y a := by
  simp [roots]

lemma card_roots (G : SimpleGraph V) (x y : V) : #(roots G x y) = coIn G.Adj univ x y := rfl

lemma commonLocal_eq (G : SimpleGraph V) (T : V → Finset V) (a x y : V) :
    commonLocal G T a x y = roots G x y ∩ T a := by
  ext z
  simp only [mem_commonLocal, mem_roots, mem_inter]
  exact ⟨fun h ↦ ⟨⟨h.2.1.symm,h.2.2.symm⟩,h.1⟩, fun h ↦ ⟨h.2,h.1.1.symm,h.1.2.symm⟩⟩

/-- Heavy wedges counted with ordered distinct leaves. -/
def heavyWedges (G : SimpleGraph V) (c : ℕ) : Finset (V×V×V) :=
  univ.filter fun ⟨a,x,y⟩ ↦ x ≠ y ∧ c < #(roots G x y) ∧ a ∈ roots G x y

/-- Residual wedges have more than `r` common witnesses outside the root's list. -/
def residualWedges (G : SimpleGraph V) (T : V → Finset V) (r : ℕ) : Finset (V×V×V) :=
  univ.filter fun ⟨a,x,y⟩ ↦ x ≠ y ∧ a ∈ roots G x y ∧ r < #(roots G x y \ T a)

theorem heavyWedges_card (G : SimpleGraph V) (c : ℕ) : #(heavyWedges G c) = tailMass G.Adj c := by
  let f (a x y : V) : ℕ := if x ≠ y ∧ c < #(roots G x y) ∧ a ∈ roots G x y then 1 else 0
  calc
    #(heavyWedges G c) = ∑ a, ∑ x, ∑ y, f a x y := by
      simp only [heavyWedges, card_filter, Fintype.sum_prod_type, f]
    _ = ∑ x, ∑ y, ∑ a, f a x y := by
      rw [sum_comm]; exact sum_congr rfl fun x _ ↦ sum_comm
    _ = _ := by
      refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
      by_cases h : x ≠ y ∧ c < #(roots G x y)
      · rw [wt, ← card_roots, if_pos h]
        simp only [f, h.1, h.2, true_and, sum_boole, Nat.cast_id]
        congr 1; ext z; simp [h.1]
      · rcases not_and_or.mp h with h|h <;> simp [wt, ← card_roots, f, h]

/-- Dichotomy: a heavy wedge is captured by the macro list, or it is residual. -/
theorem tail_split (G : SimpleGraph V) (T : V → Finset V) (t r : ℕ) :
    tailMass G.Adj (t+r) ≤ #(capturedWedges G T t) + #(residualWedges G T r) := by
  rw [← heavyWedges_card]
  refine (card_le_card (show heavyWedges G (t+r) ⊆ capturedWedges G T t ∪ residualWedges G T r from ?_)).trans
    (card_union_le _ _)
  rintro ⟨a,x,y⟩ h
  obtain ⟨hxy,hc,ha⟩ := (mem_filter.mp h).2
  by_cases hr : r < #(roots G x y \ T a)
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hxy, ha, hr⟩)
  · apply mem_union_left _
    apply mem_capturedWedges.mpr
    refine ⟨(mem_roots.mp ha).1.symm,(mem_roots.mp ha).2.symm, ?_⟩
    rw [commonLocal_eq]
    have hsum := card_sdiff_add_card_inter (roots G x y) (T a)
    omega

/-- The information used to lift an open/closed template from the clean bundle relation.
The `m`-many common neighbors of every used parcel serve as a reserve of auxiliaries. -/
def Clean {T : V → Finset V} {t : ℕ} (G : SimpleGraph V) (P : Packing T t) (m : ℕ)
    (R : Finset V) (D : Finset (V×V)) : Prop :=
  ∀ ax ∈ D, ax ∈ P.edges G ∧ P.parcel ax.1 ⊆ R ∧ ax.2 ∉ R ∧ m ≤ #(common G (P.parcel ax.1))

/-- Combined finite estimate. The error term `#V*m` comes only from discarding
parcels with too few interchangeable auxiliary witnesses. -/
theorem exists_clean_tail_bound (G : SimpleGraph V) (T : V → Finset V) {t d b : ℕ}
    (r m : ℕ) (ht : 0 < t) (hself : ∀ a, a ∈ T a) (hT : ∀ a z, z ∈ T a → a ∈ T z)
    (hb : ∀ a, #(T a) ≤ b) (hd : ∀ a, G.degree a ≤ d) :
    ∃ (P : Packing T t) (R : Finset V) (D : Finset (V×V)),
      Clean G P m R D ∧ tailMass G.Adj (t+r) ≤
      #(residualWedges G T r) + d*(t*b*2^b)*(2^(t+1)*#D + Fintype.card V*m) := by
  obtain ⟨P,hc⟩ := extract_packing G T ht hself hT hb hd
  obtain ⟨R,D,hp,hr⟩ := P.exists_clean_edges G m
  refine ⟨P,R,D,hr,(tail_split G T t r).trans ?_⟩
  rw [add_comm]
  exact Nat.add_le_add_left (hc.trans (Nat.mul_le_mul_left _ hp)) _

section Domination
variable {X Y : Type*} [Fintype X] [Fintype Y]

lemma coIn_mono {R S : X → Y → Prop} (h : ∀ x y, R x y → S x y) (x y : X) :
    coIn R univ x y ≤ coIn S univ x y := by
  apply card_le_card
  intro z hz
  obtain ⟨_,hx,hy⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨mem_univ _,h x _ hx,h y _ hy⟩

/-- Pointwise inclusion controls weighted codegree tails without any higher-moment bound. -/
lemma tailMass_mono {R S : X → Y → Prop} (h : ∀ x y, R x y → S x y) (c : ℕ) :
    tailMass R c ≤ tailMass S c := by
  refine sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ ?_
  have hh := coIn_mono h x y
  by_cases hR : x ≠ y ∧ c < coIn R univ x y
  · rw [wt, wt, if_pos hR,if_pos (And.intro hR.1 (hR.2.trans_le hh))]; exact hh
  · simp [wt,hR]

lemma edgeMass_eq_card (D : Finset (X×Y)) :
    edgeMass (fun x y ↦ (x,y) ∈ D) univ univ = #D := by
  unfold edgeMass
  simp_rw [card_filter]
  rw [← Fintype.sum_prod_type (f := fun z : X×Y ↦ if z∈D then 1 else 0)]
  simp

end Domination

/-- Both codegree tails of any such clean incidence set are dominated by the original
ordered off-diagonal graph tail at the same cutoff. -/
lemma Clean.tail_le {T : V → Finset V} {t m : ℕ} {G : SimpleGraph V} {P : Packing T t}
    {R : Finset V} {D : Finset (V×V)} (h : Clean G P m R D) (c : ℕ) :
    tailMass (fun a x ↦ (a,x) ∈ D) c ≤ tailMass G.Adj c ∧
    tailMass (fun a x ↦ (x,a) ∈ D) c ≤ tailMass G.Adj c :=
  ⟨tailMass_mono (fun a x he ↦ P.adj_of_mem_edges (h (a,x) he).1) c,
    tailMass_mono (fun a x he ↦ (P.adj_of_mem_edges (h (x,a) he).1).symm) c⟩

/-- Fine cap as a *uniform* statement, with graph class `A n G` encoding (for example)
forbidden configurations and degree caps. The density tolerance in `clean` may depend
arbitrarily on the bound `b` selected in `res`; no fixed-rate convergence is required. -/
theorem eventual_tail_cap (A : (n : ℕ) → SimpleGraph (Fin n) → Prop) {t r m : ℕ}
    {K : ℝ} (ht : 0 < t) (hK : 0 ≤ K)
    (deg : ∀ᶠ n : ℕ in atTop, ∀ G, A n G → ∀ v, (G.degree v : ℝ) ≤ K * Real.sqrt n)
    (res : ∀ ε : ℝ, 0 < ε → ∃ b : ℕ, ∀ᶠ n : ℕ in atTop, ∀ G, A n G →
      ∃ T : Fin n → Finset (Fin n), (∀ a, a ∈ T a) ∧ (∀ a z, z ∈ T a → a ∈ T z) ∧
        (∀ a, #(T a) ≤ b) ∧ (#(residualWedges G T r) : ℝ) ≤ ε * (n:ℝ)^2)
    (clean : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ G, A n G →
      ∀ (T : Fin n → Finset (Fin n)) (P : Packing T t) (R : Finset (Fin n)) (D : Finset (Fin n × Fin n)),
        Clean G P m R D → (#D : ℝ) ≤ δ * n * Real.sqrt n) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ G, A n G → (tailMass G.Adj (t+r) : ℝ) ≤ ε * (n:ℝ)^2 := by
  intro ε hε
  obtain ⟨b,hb⟩ := res (ε/3) (by positivity)
  let c : ℝ := K*(t*b*2^b : ℕ)+1
  let B : ℝ := (2^(t+1) : ℕ)
  have hc : 0 < c := by dsimp [c]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  let δ := ε/(3*c*B)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδeq : c*B*δ = ε/3 := by dsimp only [δ]; field_simp
  have hqn := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hqr : ∀ᶠ n : ℕ in atTop, 3*c*m/ε ≤ Real.sqrt n := (tendsto_atTop.mp hqn _)
  filter_upwards [deg,hb,clean δ hδ,hqr] with n hd hr hc' hq
  intro G hG
  obtain ⟨T,hself,hT,hb',hr'⟩ := hr G hG
  let d := ⌊K*Real.sqrt n⌋₊
  have hdG (a) : G.degree a ≤ d := Nat.le_floor (hd G hG a)
  obtain ⟨P,R,D,hcl,hineq⟩ := exists_clean_tail_bound G T r m ht hself hT hb' hdG
  have hDin := hc' G hG T P R D hcl
  rw [Fintype.card_fin] at hineq
  have hineq' : (tailMass G.Adj (t+r) : ℝ) ≤ #(residualWedges G T r) +
      ((d:ℝ)*(t*b*2^b : ℕ))*(B*#D+(n:ℝ)*m) := by dsimp only [B]; exact_mod_cast hineq
  let q := Real.sqrt n
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq2 : q*q = n := by simpa only [← sq] using Real.sq_sqrt (show (0:ℝ) ≤ n by positivity)
  have hdc : (d:ℝ)*(t*b*2^b : ℕ) ≤ c*q := calc
    _ ≤ (K*q)*(t*b*2^b : ℕ) := mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg hK hq0)) (by positivity)
    _ ≤ c*q := by dsimp only [c]; nlinarith
  have hm : c*m ≤ (ε/3)*q := by have := (div_le_iff₀ hε).mp hq; linarith
  calc
    _ ≤ _ := hineq'
    _ ≤ (ε/3)*(n:ℝ)^2 + c*q*(B*(δ*n*q)+(n:ℝ)*m) := by gcongr
    _ = (ε/3)*(n:ℝ)^2 + (c*B*δ)*(q*q)*n + (c*m)*q*n := by ring
    _ ≤ (ε/3)*(n:ℝ)^2 + (ε/3)*(q*q)*n + ((ε/3)*q)*q*n := by rw [hδeq]; gcongr
    _ = ε*(n:ℝ)^2 := by linear_combination (2*ε*n/3) * hq2

/-- A degree-and-tail controlled template theorem on arbitrary dense relations,
together with impossibility of lifting it, rules out dense clean parcel graphs. -/
theorem clean_sparse_of_rough (A : (n : ℕ) → SimpleGraph (Fin n) → Prop)
    (Pack : (n : ℕ) → (Fin n → Fin n → Prop) → Prop) {t m h : ℕ} {K : ℝ}
    (deg : ∀ᶠ n : ℕ in atTop, ∀ G, A n G → ∀ v, (G.degree v : ℝ) ≤ K * Real.sqrt n)
    (coarse : ∀ ρ : ℝ, 0 < ρ → ∀ᶠ n : ℕ in atTop, ∀ G, A n G → (tailMass G.Adj h : ℝ) ≤ ρ * (n:ℝ)^2)
    (rough : ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ n : ℕ in atTop, ∀ Z : Fin n → Fin n → Prop,
      δ * n * Real.sqrt n ≤ (edgeMass Z univ univ : ℝ) →
      (∀ v, (#(univ.filter (Z v)) : ℝ) ≤ K * Real.sqrt n) →
      (∀ v, (#(univ.filter (fun x ↦ Z x v)) : ℝ) ≤ K * Real.sqrt n) →
      (tailMass Z h : ℝ) ≤ ρ * (n:ℝ)^2 → (tailMass (Function.swap Z) h : ℝ) ≤ ρ * (n:ℝ)^2 → Pack n Z)
    (nolift : ∀ n G, A n G → ∀ (T : Fin n → Finset (Fin n)) (P : Packing T t) R D,
      Clean G P m R D → ¬Pack n (fun x y ↦ (x,y) ∈ D)) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ G, A n G →
      ∀ (T : Fin n → Finset (Fin n)) (P : Packing T t) (R : Finset (Fin n)) (D : Finset (Fin n × Fin n)),
        Clean G P m R D → (#D : ℝ) ≤ δ * n * Real.sqrt n := by
  intro δ hδ
  obtain ⟨ρ,hρ,hr⟩ := rough δ hδ
  filter_upwards [deg,coarse ρ hρ,hr] with n hd hc hp
  intro G hG T P R D hD
  apply le_of_not_ge
  intro he
  have hZ a x (hh : (a,x) ∈ D) := P.adj_of_mem_edges (hD (a,x) hh).1
  obtain ⟨hl,hr'⟩ := hD.tail_le h
  refine nolift n G hG T P R D hD <| hp _ ((edgeMass_eq_card D).symm ▸ he) ?_ ?_
    ((show _ ≤ _ by exact_mod_cast hl).trans (hc G hG)) ((show _ ≤ _ by exact_mod_cast hr').trans (hc G hG))
  all_goals
    intro v
    refine le_trans ?_ (hd G hG v)
    apply Nat.cast_le.mpr
    rw [← G.card_neighborFinset_eq_degree]
    apply card_le_card
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    apply (G.mem_neighborFinset ..).mpr
  · exact hZ v x hx
  · exact (hZ x v hx).symm

end Erdos713.BundleCap
