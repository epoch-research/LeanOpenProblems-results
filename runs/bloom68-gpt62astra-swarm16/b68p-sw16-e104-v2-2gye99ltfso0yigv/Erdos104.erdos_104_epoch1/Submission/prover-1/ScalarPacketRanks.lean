import Submission.ChainPackets
noncomputable section
namespace Erdos104.ScalarPacketRanks
open Finset Function ChainPackets
attribute [local instance low] Classical.propDecidable
def flip {n : ℕ} (rev : Bool) (i : Fin n) : Fin n := if rev then i.rev else i
@[simp] theorem flip_flip {n : ℕ} (rev : Bool) (i : Fin n) : flip rev (flip rev i) = i := by
  cases rev <;> simp [flip]
def rank (S : Finset ℝ) (rev : Bool) (x : ℝ) : ℕ :=
  if h : x ∈ S then (flip rev ((S.orderIsoOfFin rfl).symm ⟨x,h⟩)).val else S.card
def read (S : Finset ℝ) (rev : Bool) (j : ℕ) : ℝ :=
  if h : j < S.card then (S.orderIsoOfFin rfl (flip rev ⟨j,h⟩)).val else 0
theorem rank_lt {S : Finset ℝ} (rev : Bool) {x : ℝ} (hx : x ∈ S) : rank S rev x < S.card := by
  rw [rank, dif_pos hx]; exact Fin.isLt _
theorem read_rank {S : Finset ℝ} (rev : Bool) {x : ℝ} (hx : x ∈ S) : read S rev (rank S rev x) = x := by
  have hi : rank S rev x = (flip rev ((S.orderIsoOfFin rfl).symm ⟨x,hx⟩)).val := dif_pos hx
  rw [hi, read, dif_pos (Fin.isLt _)]
  change (S.orderIsoOfFin rfl (flip rev (flip rev ((S.orderIsoOfFin rfl).symm ⟨x,hx⟩)))).val = x
  rw [flip_flip, OrderIso.apply_symm_apply]
def Earlier (rev : Bool) (x y : ℝ) : Prop := if rev then y < x else x < y
theorem rank_lt_iff {S : Finset ℝ} (rev : Bool) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    rank S rev x < rank S rev y ↔ Earlier rev x y := by
  rw [rank, dif_pos hx, rank, dif_pos hy, ← Fin.lt_def]
  cases rev
  · exact (S.orderIsoOfFin rfl).symm.lt_iff_lt
  · exact Fin.rev_lt_rev.trans (S.orderIsoOfFin rfl).symm.lt_iff_lt
variable {M : Type*}
def RowInj (T : Finset M) (a b : M → ℝ) : Prop :=
  ∀ e ∈ T, ∀ f ∈ T, a e = a f → b e = b f → e = f
def RowOrder (T : Finset M) (a b c : M → ℝ) (rev : Bool) : Prop :=
  ∀ e ∈ T, ∀ f ∈ T, a e = a f → b e < b f → Earlier rev (c e) (c f)
structure Rows (E T : Finset M) (a b c : M → ℝ) (n : ℕ) (rev : Bool) : Prop where
  sub : T ⊆ E
  cardA : (E.image a).card ≤ n
  cardB : (E.image b).card ≤ n
  cardC : (E.image c).card ≤ n
  inj : RowInj T a b
  order : RowOrder T a b c rev
variable {E T : Finset M} {a b c : M → ℝ} {n L k : ℕ} {rev : Bool}
def PairCap (U : Finset M) (f g : M → ℝ) (q : ℕ) : Prop :=
  ∀ x y : ℝ, (U.filter fun e => f e = x ∧ g e = y).card ≤ q
theorem PairCap.mono {q : ℕ} (h : PairCap E a b q) (hs : T ⊆ E) : PairCap T a b q :=
  fun x y => (card_le_card (filter_subset_filter _ hs)).trans (h x y)
theorem faithful_subset (T : Finset M) (a b : M → ℝ) (q : ℕ) (hq : PairCap T a b q) :
    ∃ U ⊆ T, RowInj U a b ∧ T.card ≤ q * U.card := by
  let f (e : M) := (a e, b e)
  have hs : Set.SurjOn f (↑T) (↑(T.image f)) := by rw [coe_image]; exact Set.surjOn_image _ _
  obtain ⟨U,hU,hi,himg⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ hs
  refine ⟨U,hU,fun _ he _ hf ha hb => hi he hf (Prod.ext ha hb),?_⟩
  have hc := T.card_le_mul_card_image (f := f) q fun z _ => by
    simpa only [f, Prod.ext_iff] using hq z.1 z.2
  rwa [← himg,card_image_of_injOn hi] at hc
theorem RowOrder.mono {U : Finset M} (h : RowOrder T a b c rev) (hs : U ⊆ T) :
    RowOrder U a b c rev := fun e he f hf => h e (hs he) f (hs hf)
def Rows.toData (h : Rows E T a b c n rev) : Data M ℝ n where
  marks := T
  rows := T.image a
  row := a
  b e := rank (E.image b) false (b e)
  c e := rank (E.image c) rev (c e)
  row_mem _ he := mem_image_of_mem _ he
  ranks _ he := ⟨(rank_lt false (mem_image_of_mem b (h.sub he))).trans_le h.cardB,
    (rank_lt rev (mem_image_of_mem c (h.sub he))).trans_le h.cardC⟩
  chain e he f hf ha hne := by
    have go {x y : M} (hx : x ∈ T) (hy : y ∈ T) (hxy : a x = a y) (hb : b x < b y) :=
      And.intro ((rank_lt_iff false (mem_image_of_mem b (h.sub hx)) (mem_image_of_mem b (h.sub hy))).mpr hb)
        ((rank_lt_iff rev (mem_image_of_mem c (h.sub hx)) (mem_image_of_mem c (h.sub hy))).mpr
          (h.order x hx y hy hxy hb))
    rcases lt_trichotomy (b e) (b f) with hb | hb | hb
    · exact Or.inl (go he hf ha hb)
    · exact (hne (h.inj e he f hf ha hb)).elim
    · exact Or.inr (go hf he ha.symm hb)
def binPair (E : Finset M) (b c : M → ℝ) (rev : Bool) (L : ℕ) (e : M) : ℕ × ℕ :=
  (rank (E.image b) false (b e) / L, rank (E.image c) rev (c e) / L)
structure Family (h : Rows E T a b c n rev) (L k : ℕ) (hL : 0 < L) where
  anchors : Finset M
  code : Data.Code L k
  sub : anchors ⊆ T
  loss : T.card ≤ k * (T.image a).card * (2*(n/L)+1) + L^(2*(k+1))*anchors.card
  packet : (e : anchors) → h.toData.Packet L k e.val
  uniform : ∀ e, (packet e).code hL = code
theorem Rows.extract (h : Rows E T a b c n rev) (L k : ℕ) (hL : 0 < L) : Nonempty (Family h L k hL) := by
  obtain ⟨S, v, hS, hloss, hpack⟩ := h.toData.extract L k hL
  exact ⟨⟨S, v, hS, hloss, fun e => (hpack e.val e.property).choose,
    fun e => (hpack e.val e.property).choose_spec⟩⟩
namespace Family
variable {h : Rows E T a b c n rev} {hL : 0 < L} (F : Family h L k hL)
def edge (e : F.anchors) : ℕ × ℕ := binPair E b c rev L e.val
def slot (e : F.anchors) : Fin (k+1) → M := (F.packet e).slot
@[simp] theorem start (e : F.anchors) : F.slot e 0 = e.val := (F.packet e).start
theorem slot_injective (e : F.anchors) : Injective (F.slot e) := (F.packet e).inj
theorem slot_mem (e : F.anchors) (i : Fin (k+1)) : F.slot e i ∈ T :=
  (h.toData.mem_cell.mp ((F.packet e).vertices i)).1
theorem slot_mem_original (e : F.anchors) (i : Fin (k+1)) : F.slot e i ∈ E := h.sub (F.slot_mem e i)
theorem slot_row (e : F.anchors) (i : Fin (k+1)) : a (F.slot e i) = a e.val :=
  congrArg Prod.fst (h.toData.mem_cell.mp ((F.packet e).vertices i)).2
theorem slot_bins (e : F.anchors) (i : Fin (k+1)) : binPair E b c rev L (F.slot e i) = F.edge e := by
  obtain ⟨hi,hkey⟩ := h.toData.mem_cell.mp ((F.packet e).vertices i)
  obtain ⟨hb,hc⟩ := h.toData.bins_eq hi (F.sub e.property) hkey
  exact Prod.ext hb hc
theorem scalar_injective (e : F.anchors) : Injective (b ∘ F.slot e) ∧ Injective (c ∘ F.slot e) := by
  obtain ⟨hb,hc⟩ := (F.packet e).ranks_injective
  exact ⟨fun _ _ he => hb (congrArg (rank (E.image b) false) he),
    fun _ _ he => hc (congrArg (rank (E.image c) rev) he)⟩
def bDict (u : ℕ) (i : Fin (k+1)) : ℝ := read (E.image b) false (L*u + (F.code.1 i).val)
def cDict (v : ℕ) (i : Fin (k+1)) : ℝ := read (E.image c) rev (L*v + (F.code.2 i).val)
theorem decode (e : F.anchors) (i : Fin (k+1)) :
    b (F.slot e i) = F.bDict (F.edge e).1 i ∧ c (F.slot e i) = F.cDict (F.edge e).2 i := by
  have hs := (F.packet e).decode hL i
  rw [F.uniform e] at hs
  have hm := F.slot_mem_original e i
  exact ⟨(read_rank false (mem_image_of_mem b hm)).symm.trans (congrArg (read (E.image b) false) hs.1),
    (read_rank rev (mem_image_of_mem c hm)).symm.trans (congrArg (read (E.image c) rev) hs.2)⟩
theorem separate (e f : F.anchors) (i j : Fin (k+1)) :
    (b (F.slot e i) = b (F.slot f j) → (F.edge e).1 = (F.edge f).1) ∧
    (c (F.slot e i) = c (F.slot f j) → (F.edge e).2 = (F.edge f).2) := by
  rw [← F.slot_bins e i, ← F.slot_bins f j]
  exact ⟨fun hb => congrArg (fun x => rank (E.image b) false x / L) hb,
    fun hc => congrArg (fun x => rank (E.image c) rev x / L) hc⟩
def edges : Finset (ℕ × ℕ) := F.anchors.image (binPair E b c rev L)
theorem edges_subset : F.edges ⊆ (range n) ×ˢ (range n) := by
  intro z hz
  obtain ⟨e,he,rfl⟩ := mem_image.mp hz
  obtain ⟨hb,hc⟩ := h.toData.ranks e (F.sub he)
  exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_le_self _ _).trans_lt hb),
    mem_range.mpr ((Nat.div_le_self _ _).trans_lt hc)⟩
theorem loss_le (F : Family h L k hL) :
    T.card ≤ k*n*(2*(n/L)+1) + L^(2*(k+1))*F.anchors.card := by
  exact F.loss.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left k
    ((card_le_card (image_subset_image h.sub)).trans h.cardA))) _)
theorem edge_fiber_le {q : ℕ} (hq : PairCap T b c q) (z : ℕ × ℕ) :
    (F.anchors.filter fun e => binPair E b c rev L e = z).card ≤ q := by
  refine (card_le_card (t := T.filter fun e => b e = F.bDict z.1 0 ∧ c e = F.cDict z.2 0) ?_).trans
    (hq _ _)
  intro e he
  obtain ⟨hm,hz⟩ := mem_filter.mp he
  let x : F.anchors := ⟨e,hm⟩
  have hz' : F.edge x = z := hz
  have h0 := F.decode x 0
  rw [F.start, hz'] at h0
  exact mem_filter.mpr ⟨F.sub hm,h0⟩
theorem anchors_le_edges {q : ℕ} (hq : PairCap T b c q) : F.anchors.card ≤ q * F.edges.card :=
  F.anchors.card_le_mul_card_image q fun z _ => F.edge_fiber_le hq z
theorem graph_budget {q : ℕ} (hq : PairCap T b c q) :
    T.card ≤ k*n*(2*(n/L)+1) + L^(2*(k+1))*(q*F.edges.card) :=
  F.loss_le.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (F.anchors_le_edges hq)) _)
theorem realize_edge {z : ℕ × ℕ} (hz : z ∈ F.edges) :
    ∃ (e : F.anchors), F.edge e = z ∧ ∀ i : Fin (k+1), F.slot e i ∈ T ∧
      a (F.slot e i) = a e.val ∧ b (F.slot e i) = F.bDict z.1 i ∧ c (F.slot e i) = F.cDict z.2 i := by
  obtain ⟨e,he,hz⟩ := mem_image.mp hz
  let x : F.anchors := ⟨e,he⟩
  have hx : F.edge x = z := hz
  refine ⟨x,hx,fun i => ⟨F.slot_mem x i,F.slot_row x i,?_⟩⟩
  simpa only [hx] using F.decode x i
theorem dict_injective {z : ℕ × ℕ} (hz : z ∈ F.edges) : Injective (F.bDict z.1) ∧ Injective (F.cDict z.2) := by
  obtain ⟨x,rfl,_⟩ := F.realize_edge hz
  rw [show F.bDict (F.edge x).1 = b ∘ F.slot x from funext fun i => (F.decode x i).1.symm,
    show F.cDict (F.edge x).2 = c ∘ F.slot x from funext fun i => (F.decode x i).2.symm]
  exact F.scalar_injective x
theorem dense_edges {J q : ℕ} (hd : n^2 ≤ J*T.card) (hscale : 8*J*k ≤ L) (hbig : 4*J*k ≤ n)
    (hq : PairCap T b c q) : n^2 ≤ 2*J*L^(2*(k+1))*(q*F.edges.card) := by
  let w := 2*(n/L)+1
  have h₁ : 4*(J*k*w) ≤ 2*n := calc
    _ = (8*J*k)*(n/L) + 4*J*k := by dsimp [w]; ring
    _ ≤ L*(n/L)+n := Nat.add_le_add (Nat.mul_le_mul_right _ hscale) hbig
    _ ≤ n+n := Nat.add_le_add_right (by simpa [Nat.mul_comm] using Nat.div_mul_le_self n L) _
    _ = _ := by omega
  have h₂ : 2*(J*k*w) ≤ n := by omega
  have h₃ : 2*J*(k*n*w) ≤ n^2 := calc
    _ = (2*(J*k*w))*n := by ring
    _ ≤ n*n := Nat.mul_le_mul_right _ h₂
    _ = _ := (sq n).symm
  let count := L^(2*(k+1))*(q*F.edges.card)
  have h₄ : n^2 ≤ J*(k*n*w+count) := hd.trans (Nat.mul_le_mul_left _ (F.graph_budget hq))
  have h₅ : 2*(n^2) ≤ 2*J*(k*n*w) + 2*J*count := calc
    _ ≤ 2*(J*(k*n*w+count)) := Nat.mul_le_mul_left _ h₄
    _ = _ := by ring
  have : n^2 ≤ 2*J*count := by omega
  simpa only [count, Nat.mul_assoc] using this
end Family
end Erdos104.ScalarPacketRanks
