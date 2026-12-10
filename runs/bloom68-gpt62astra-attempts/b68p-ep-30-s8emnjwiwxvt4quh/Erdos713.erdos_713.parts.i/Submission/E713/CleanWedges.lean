import Submission.E713.PackCore
import Submission.E713.FanMarked

/-! # Marked wedges and their pin certificates

A room only has to supply a nine-arm fan at its mark whose other center end
avoids one prescribed label. The spare arm then handles the same label among
the inner vertices. Terminals are filtered just once, against the whole room.
-/
namespace E713.Pack.Clean
open SimpleGraph Finset Fan Gadget
open scoped Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Ordered wedges centered at `a` with a second common neighbor. -/
noncomputable def wedges (a : V) : Finset (V × V) :=
  ((N G a) ×ˢ (N G a)).filter fun p => p.2 ≠ p.1 ∧ 2 ≤ w G p.1 p.2

theorem mem_wedges {a : V} {p : V × V} : p ∈ wedges G a ↔
    p.1 ≠ p.2 ∧ G.Adj a p.1 ∧ G.Adj a p.2 ∧ 2 ≤ w G p.1 p.2 := by
  simp only [wedges, mem_filter, mem_product, mem_neighborFinset]; tauto

noncomputable def heavy (R J : ℕ) : Finset V :=
  univ.filter fun a => R^2 ≤ J * (wedges G a).card

theorem wedges_mono {B : SimpleGraph V} (h : B ≤ G) (a : V) : wedges B a ⊆ wedges G a := by
  intro p hp
  obtain ⟨hn,hx,hy,hw⟩ := (mem_wedges B).mp hp
  refine (mem_wedges G).mpr ⟨hn,h hx,h hy,hw.trans (card_le_card ?_)⟩
  intro b hb; obtain ⟨hu,hv⟩ := mem_common.mp hb
  exact mem_common.mpr ⟨h hu,h hv⟩

theorem outside_eq (A : Finset V) : outsideWedges G A =
    ∑ a : V, if a ∈ A then 0 else (wedges G a).card := by
  unfold outsideWedges arcs
  apply sum_congr rfl; intro a _
  by_cases h : a ∈ A
  · simp [h]
  · simp only [h, if_false, wedges, card_filter, sum_product]

theorem outside_bound {B : SimpleGraph V} {R K J : ℕ} (h : B ≤ G) (win : Window G R K) :
    J * outsideWedges B (heavy G R J) ≤ R^4 := by
  rw [outside_eq, mul_sum]
  calc
    _ ≤ ∑ _ : V, R^2 := by
      apply sum_le_sum; intro a _
      split_ifs with ha
      · simp
      · have hs : J * (wedges G a).card < R^2 := by simpa [heavy] using ha
        exact (Nat.mul_le_mul_left _ (card_le_card (wedges_mono G h a))).trans hs.le
    _ ≤ R^2 * R^2 := by simpa using Nat.mul_le_mul_right (R^2) win.card_le
    _ = _ := by ring

/-- Wedges whose two terminals both miss the room. -/
noncomputable def retained (a : V) (Q : Finset V) :=
  (wedges G a).filter fun p => p.1 ∉ Q ∧ p.2 ∉ Q

theorem retained_swap {a : V} {Q : Finset V} {p : V × V} (hp : p ∈ retained G a Q) :
    p.swap ∈ retained G a Q := by
  obtain ⟨h,hu,hv⟩ := mem_filter.mp hp
  obtain ⟨hn,hx,hy,hw⟩ := (mem_wedges G).mp h
  exact mem_filter.mpr ⟨(mem_wedges G).mpr ⟨hn.symm,hy,hx,by
    change 2 ≤ (common G p.2 p.1).card; rwa [common_comm]⟩,hv,hu⟩

theorem discard_bound (a : V) (Q : Finset V) :
    (wedges G a).card ≤ (retained G a Q).card + 2 * Q.card * G.degree a := by
  let hit := (Q ×ˢ N G a) ∪ (N G a ×ˢ Q)
  have sub : wedges G a ⊆ retained G a Q ∪ hit := by
    intro p hp; obtain ⟨_,hx,hy,_⟩ := (mem_wedges G).mp hp
    by_cases hu : p.1 ∈ Q
    · exact mem_union_right _ (mem_union_left _ (mem_product.mpr ⟨hu,(G.mem_neighborFinset ..).mpr hy⟩))
    by_cases hv : p.2 ∈ Q
    · exact mem_union_right _ (mem_union_right _ (mem_product.mpr ⟨(G.mem_neighborFinset ..).mpr hx,hv⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨hp,hu,hv⟩)
  have hh : hit.card ≤ 2 * Q.card * G.degree a := calc
    _ ≤ (Q ×ˢ N G a).card + (N G a ×ˢ Q).card := card_union_le ..
    _ = _ := by simp only [card_product, card_neighborFinset_eq_degree]; ring
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left hh _))

theorem retained_mass {R K J : ℕ} (win : Window G R K) (hR : 160*J*K ≤ R)
    {a : V} (ha : a ∈ heavy G R J) {Q : Finset V} (hQ : Q.card ≤ 40) :
    R^2 ≤ (2*J) * (retained G a Q).card := by
  have h := (mem_filter.mp ha).2
  have lost : 2 * Q.card * G.degree a ≤ 2 * 40 * (K*R) := by gcongr; exact win.max_deg a
  have b := (discard_bound G a Q).trans (Nat.add_le_add_left lost _)
  have e := (show R^2 ≤ J*(wedges G a).card from h).trans (Nat.mul_le_mul_left J b)
  nlinarith only [e, Nat.mul_le_mul_right R hR]

/-- Exact support of an individual fan. -/
noncomputable def vertices {a c : V} (F : FanAt G 9 a c) : Finset V :=
  insert a (insert c (univ.map F.inner))

omit [Fintype V] in
theorem vertices_card {a c : V} (F : FanAt G 9 a c) : (vertices G F).card ≤ 20 := by
  have h := card_insert_le a (insert c (univ.map F.inner))
  have h' := card_insert_le c (univ.map F.inner)
  simp only [card_map, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h'
  unfold vertices; omega

/-- Whenever `b` is prescribed, we can choose a fan in this room whose other
central endpoint is not `b`. No avoidance hypothesis on the arms is needed. -/
def Stock (a : V) (Q : Finset V) : Prop :=
  ∀ b, ∃ c, b ≠ c ∧ ∃ F : FanAt G 9 a c, vertices G F ⊆ Q

theorem build_pin {a : V} {Q : Finset V} (supply : Stock G a Q) {p : V × V}
    (hp : p ∈ retained G a Q) {b : V} (hb : b ∈ common G p.1 p.2) (hba : b ≠ a) :
    ∃ P : PinAt G p.1 p.2, ∀ q, P.inside q ∈ insert b Q := by
  obtain ⟨c,hbc,F,hF⟩ := supply b
  obtain ⟨i,hi⟩ := exists_omitArm_avoiding F b
  let T := omitArm F i
  obtain ⟨h,hu,hv⟩ := mem_filter.mp hp
  obtain ⟨hn,hx,hy,_⟩ := (mem_wedges G).mp h
  obtain ⟨hxb,hyb⟩ := mem_common.mp hb
  have labs (q : PinV) : fanLabel T b q ∈ insert b Q := by
    cases q with
    | b => exact mem_insert_self ..
    | a => exact mem_insert_of_mem (hF (mem_insert_self ..))
    | c => exact mem_insert_of_mem (hF (mem_insert_of_mem (mem_insert_self ..)))
    | arm j e =>
      exact mem_insert_of_mem (hF (mem_insert_of_mem (mem_insert_of_mem
        (mem_map_of_mem F.inner (mem_univ (i.succAbove j,e))))))
  have sqr (e w : Bool) : G.Adj (pick p.1 p.2 e) (pick a b w) := by
    cases e <;> cases w <;> first | exact hx.symm | exact hy.symm | exact hxb | exact hyb
  have fresh (q : PinV) : fanLabel T b q ≠ p.1 ∧ fanLabel T b q ≠ p.2 := by
    have hq := labs q
    constructor
    · rintro he; rw [he] at hq; exact (mem_insert.mp hq).elim hxb.ne hu
    · rintro he; rw [he] at hq; exact (mem_insert.mp hq).elim hyb.ne hv
  exact ⟨PinAt.ofFan T hn sqr hba hbc hi fresh, labs⟩

/-- Turn separated stocked rooms into the public certification interface. -/
noncomputable def certificates (S : Finset V) (Q : V → Finset V)
    (mem : ∀ a ∈ S, a ∈ Q a)
    (sep : ∀ a ∈ S, ∀ d ∈ S, a ≠ d → Disjoint (Q a) (Q d))
    (stock : ∀ a ∈ S, Stock G a (Q a)) : Clusters G where
  marks := S
  rooms := Q
  mark_mem := mem
  separated := sep
  rel a := retained G a (Q a)
  symm _ _ hp := retained_swap G hp
  good _ _ _ hp := (mem_wedges G).mp (mem_filter.mp hp).1
  buildPin a ha _ hp _ hb hba := build_pin G (stock a ha) hp hb hba

end E713.Pack.Clean
