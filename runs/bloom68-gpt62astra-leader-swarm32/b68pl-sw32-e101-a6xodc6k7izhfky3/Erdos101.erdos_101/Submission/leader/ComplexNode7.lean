import Submission.CompGeo
import Submission.ComplexSplit5

/-! Finite component carrier for complex, rather than ordered, affine incidence.
The axis on each side is chosen BEFORE descending the pruning tree. The
result uses the SAME `CompGeo.Split` proposition as for two real packets. -/
namespace Erdos101.ComplexNode7
noncomputable section
open CompGeo (slot cell Split)
open ComplexSplit (proj)
variable {A E C : Type*}

/-- The displacement within a packet of the colored edge. -/
def jump (x : Fin 4 → A → ℂ) (v : E → Fin 4 → A) (e : E) (k : Bool) : ℂ :=
  x (slot k true) (v e (slot k true)) - x (slot k false) (v e (slot k false))

def Oriented (x : Fin 4 → A → ℂ) (v : E → Fin 4 → A) (axis : Bool → Fin 4) (e : E) :=
  ∀ k, ‖jump x v e k‖ ≤ 2*proj (axis k) (jump x v e k)

/-- Pin a pair of complex longitudinal sectors on one subfamily of
relative size ≥1/16. No expenditure of a sector factor in descendants. -/
theorem pin (x : Fin 4 → A → ℂ) (v : E → Fin 4 → A) (T : Finset E) :
    ∃ axis : Bool → Fin 4, ∃ B : Finset E, B ⊆ T ∧ T.card ≤ 16*B.card ∧ ∀ e ∈ B, Oriented x v axis e := by
  let D : ComplexSplit.System (Bool × ℂ) E := {
    side := Prod.fst, x := Prod.snd, y := fun _ => 0
    pt := fun e k j => (k,x (slot k j) (v e (slot k j)))
    m := fun _ => 0, b := fun _ => 0
    side_pt := fun _ _ _ => rfl, mark := fun _ _ _ => by simp }
  exact D.pin T

private def side (i : Fin 4) : Bool := decide (2 ≤ i.val)

@[simp] private theorem side_slot (k j : Bool) : side (slot k j) = k := by
  cases k <;> cases j <;> rfl

private theorem exists_slot (i : Fin 4) : ∃ k j, i = slot k j := by
  fin_cases i
  · exact ⟨false, false, rfl⟩
  · exact ⟨false, true, rfl⟩
  · exact ⟨true, false, rfl⟩
  · exact ⟨true, true, rfl⟩

private theorem slot_ne_flip (k j : Bool) : slot k j ≠ slot k (!j) := by
  cases k <;> cases j <;> decide

private abbrev Site (S : Fin 4 → Finset A) := (i : Fin 4) × ↥(S i)

private def mark {S : Fin 4 → Finset A} {T : Finset E} {v : E → Fin 4 → A}
    (hs : ∀ e ∈ T, ∀ i, v e i ∈ S i) (e : ↥T) (k j : Bool) : Site S :=
  ⟨slot k j, v e (slot k j), hs _ e.property _⟩

private theorem site_card_le {S : Fin 4 → Finset A} {N : ℕ} (hmax : ∀ i, (S i).card ≤ N) :
    Fintype.card (Site S) ≤ 4 * N := calc
  Fintype.card (Site S) = ∑ i, (S i).card := by simp [Site]
  _ ≤ ∑ _i : Fin 4, N := Finset.sum_le_sum fun i _ => hmax i
  _ = 4 * N := by simp

/-- On a fiber of slot `i`, the partner in any other slot determines the edge. -/
private theorem partner_inj [DecidableEq A] {T : Finset E} {v : E → Fin 4 → A}
    (hp : ∀ i l, i ≠ l → Set.InjOn (fun e => (v e i, v e l)) (T : Set E))
    {i l : Fin 4} (hil : i ≠ l) (a : A) :
    Set.InjOn (fun e => v e l) (↑(T.filter fun e => v e i = a) : Set E) := by
  intro e he f hf hef
  obtain ⟨he, ea⟩ := Finset.mem_filter.mp he
  obtain ⟨hf, fa⟩ := Finset.mem_filter.mp hf
  exact hp i l hil he hf (Prod.ext (ea.trans fa.symm) hef)

private theorem nonempty_of_mass {P : Finset A} {N K : ℕ} (hN : 0 < N) (h : N ≤ K * P.card) :
    P.Nonempty := Finset.card_pos.mp (Nat.pos_of_mul_pos_left (hN.trans_le h))

/-- Once a label has a neighbor in the partner slot, we can apply the same
minimum-degree argument back from that neighbor. This gives the bound in *both*
slots, not just in the slot opposite the first witness. -/
private theorem large_of_edge_eq [DecidableEq A] [DecidableEq C]
    {S : Fin 4 → Finset A} {T : Finset E} {v : E → Fin 4 → A} {c : Fin 4 → A → C} {N K : ℕ}
    (hs : ∀ e ∈ T, ∀ i, v e i ∈ S i)
    (hp : ∀ i l, i ≠ l → Set.InjOn (fun e => (v e i, v e l)) (T : Set E))
    (hd : ∀ i, ∀ a ∈ S i, N ≤ K * (T.filter fun e => v e i = a).card)
    (hN : 0 < N) (hc : ∀ e ∈ T, ∀ k j j', c (slot k j) (v e (slot k j)) = c (slot k j') (v e (slot k j')))
    (k j : Bool) (I : C) (hit : (cell S c (slot k j) I).Nonempty) :
    ∀ j', N ≤ K * (cell S c (slot k j') I).card := by
  have cross (j : Bool) (h : (cell S c (slot k j) I).Nonempty) :
      N ≤ K * (cell S c (slot k (!j)) I).card := by
    obtain ⟨a, ha⟩ := h
    obtain ⟨ha, hI⟩ := Finset.mem_filter.mp ha
    apply (hd _ a ha).trans
    apply Nat.mul_le_mul_left
    apply Finset.card_le_card_of_injOn (fun e => v e (slot k (!j))) _ (partner_inj hp (slot_ne_flip k j) a)
    intro e he
    obtain ⟨he, ea⟩ := Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨hs e he _, ?_⟩
    exact (hc e he k (!j) j).trans (ea ▸ hI)
  have h₁ := cross j hit
  have h₀ := cross (!j) (nonempty_of_mass hN h₁)
  simp only [Bool.not_not] at h₀
  intro j'
  by_cases h : j' = j
  · simpa only [h] using h₀
  · rw [Bool.eq_not_of_ne h]; exact h₁

/-- Inject each edge through a supported label into the actual graph-neighborhood,
using its partner vertex (not the edge itself). -/
private theorem fiber_le_neighbors [DecidableEq A]
    {S : Fin 4 → Finset A} {T : Finset E} {v : E → Fin 4 → A}
    (hs : ∀ e ∈ T, ∀ i, v e i ∈ S i)
    (hp : ∀ i l, i ≠ l → Set.InjOn (fun e => (v e i, v e l)) (T : Set E))
    (D : ComplexSplit.System (Site S) ↥T) [DecidableRel D.sameGraph.Adj]
    (hpt : ∀ e k j, D.pt e k j = mark hs e k j)
    (k j : Bool) (a : A) (ha : a ∈ S (slot k j)) :
    (T.filter fun e => v e (slot k j) = a).card ≤
      (Finset.univ.filter (D.sameGraph.Adj (⟨slot k j, a, ha⟩ : Site S))).card := by
  let p : Site S := ⟨slot k j, a, ha⟩
  let s := T.filter fun e => v e (slot k j) = a
  let edge (t : ↥s) : ↥T := ⟨t.val, (Finset.mem_filter.mp t.property).1⟩
  have src (t : ↥s) : D.pt (edge t) k j = p := by
    rw [hpt]
    exact congrArg (Sigma.mk (slot k j)) (Subtype.ext (Finset.mem_filter.mp t.property).2)
  have adj (t : ↥s) : D.sameGraph.Adj p (D.pt (edge t) k (!j)) := by
    refine ⟨?_, edge t, k, j, !j, src t, rfl⟩
    rw [hpt]
    exact fun h => slot_ne_flip k j (congrArg Sigma.fst h)
  let F (t : ↥s) : ↥(Finset.univ.filter (D.sameGraph.Adj p)) :=
    ⟨D.pt (edge t) k (!j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, adj t⟩⟩
  apply Finset.card_le_card_of_injective (f := F)
  intro t t' h
  apply Subtype.ext
  apply partner_inj hp (slot_ne_flip k j) a t.property t'.property
  have heq : D.pt (edge t) k (!j) = D.pt (edge t') k (!j) := congrArg Subtype.val h
  rw [hpt, hpt] at heq
  exact congrArg (fun z : Site S => z.2.val) heq

/-- Finite component IDs in a caller-independent universe. -/
private theorem component_embedding {V : Type*} [Fintype V] (G : SimpleGraph V) {n : ℕ}
    (hn : Fintype.card V ≤ n) : Nonempty (G.ConnectedComponent ↪ Fin (n + 1)) := by
  classical
  let _ := Fintype.ofFinite G.ConnectedComponent
  have h := Fintype.card_le_of_surjective G.connectedComponentMk (fun c => Quot.exists_rep c)
  have hc : Fintype.card G.ConnectedComponent ≤ n + 1 := h.trans (hn.trans (Nat.le_succ _))
  exact ⟨(Fintype.equivFin _).toEmbedding.trans ⟨Fin.castLE hc, Fin.castLE_injective hc⟩⟩

/-- Extend functions on supported tagged sites without creating new used colors
on any slot: off the support we use a supported label of that very slot. -/
private def retract [DecidableEq A] {S : Fin 4 → Finset A}
    (dflt : (i : Fin 4) → ↥(S i)) (i : Fin 4) (a : A) : ↥(S i) :=
  if h : a ∈ S i then ⟨a, h⟩ else dflt i

private def pull [DecidableEq A] {S : Fin 4 → Finset A} (dflt : (i : Fin 4) → ↥(S i))
    (f : Site S → C) (i : Fin 4) (a : A) : C := f ⟨i, retract dflt i a⟩

private theorem pull_at [DecidableEq A] {S : Fin 4 → Finset A} (dflt : (i : Fin 4) → ↥(S i))
    (f : Site S → C) (i : Fin 4) (a : A) (ha : a ∈ S i) :
    pull dflt f i a = f ⟨i, a, ha⟩ := by simp [pull, retract, ha]

private theorem pull_pt [DecidableEq A] {S : Fin 4 → Finset A} {T : Finset E} {v : E → Fin 4 → A}
    (hs : ∀ e ∈ T, ∀ i, v e i ∈ S i) (D : ComplexSplit.System (Site S) ↥T)
    (hpt : ∀ e k j, D.pt e k j = mark hs e k j) (dflt : (i : Fin 4) → ↥(S i))
    (f : Site S → C) (e : ↥T) (k j : Bool) :
    pull dflt f (slot k j) (v e (slot k j)) = f (D.pt e k j) := by
  rw [hpt]; exact pull_at dflt f _ _ (hs _ e.property _)

private theorem color_eq [DecidableEq A] {S : Fin 4 → Finset A} {T : Finset E} {v : E → Fin 4 → A}
    (hs : ∀ e ∈ T, ∀ i, v e i ∈ S i) (D : ComplexSplit.System (Site S) ↥T)
    (hpt : ∀ e k j, D.pt e k j = mark hs e k j) (dflt : (i : Fin 4) → ↥(S i))
    (encode : D.sameGraph.ConnectedComponent → C) :
    let c := pull dflt (encode ∘ D.sameGraph.connectedComponentMk)
    ∀ e ∈ T, ∀ k j j', c (slot k j) (v e (slot k j)) = c (slot k j') (v e (slot k j')) := by
  dsimp only
  intro e he k j j'
  let t : ↥T := ⟨e, he⟩
  exact (pull_pt hs D hpt dflt (encode ∘ D.sameGraph.connectedComponentMk) t k j).trans <| (congrArg encode (D.same_component t k j j')).trans
    (pull_pt hs D hpt dflt (encode ∘ D.sameGraph.connectedComponentMk) t k j').symm

private theorem pull_covers [DecidableEq A] [DecidableEq C] {S : Fin 4 → Finset A}
    (dflt : (i : Fin 4) → ↥(S i)) (f : Site S → C) (i : Fin 4) (a : A) :
    (cell S (pull dflt f) i (pull dflt f i a)).Nonempty := by
  let t := retract dflt i a
  exact ⟨t, Finset.mem_filter.mpr ⟨t.property, pull_at dflt f i t t.property⟩⟩

private theorem pull_hits [DecidableEq A] [DecidableEq C] {S : Fin 4 → Finset A} {N K : ℕ}
    (dflt : (i : Fin 4) → ↥(S i)) (f : Site S → C) (hN : 0 < N)
    (large : ∀ k j I, (cell S (pull dflt f) (slot k j) I).Nonempty →
      ∀ j', N ≤ K * (cell S (pull dflt f) (slot k j') I).card)
    (k : Bool) (p : Site S) (hk : side p.1 = k) (j : Bool) :
    (cell S (pull dflt f) (slot k j) (f p)).Nonempty := by
  rcases p with ⟨i, a, ha⟩
  obtain ⟨l, j₀, rfl⟩ := exists_slot i
  change side (slot l j₀) = k at hk
  rw [side_slot] at hk
  subst l
  apply nonempty_of_mass hN (large k j₀ _ _ j)
  exact ⟨a, Finset.mem_filter.mpr ⟨ha, pull_at dflt f _ _ ha⟩⟩

private theorem nonflat_of_distinct {V F : Type*} (D : ComplexSplit.System V F)
    (hδ : ∀e k, D.x (D.pt e k true) - D.x (D.pt e k false) ≠ 0) (e₀ e₁ : F)
    (hne : (D.m e₀, D.b e₀) ≠ (D.m e₁, D.b e₁)) :
    ¬ ∃ m b : ℂ, ∀ p, D.y p = m * D.x p + b := by
  rintro ⟨m, b, hall⟩
  have key (e : F) : (D.m e, D.b e) = (m, b) := by
    have h₀ := (D.mark e false false).symm.trans (hall _)
    have h₁ := (D.mark e false true).symm.trans (hall _)
    have hz : (D.m e - m) * (D.x (D.pt e false true) - D.x (D.pt e false false)) = 0 := by
      linear_combination h₁ - h₀
    have hm := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (hδ e false))
    rw [hm] at h₀; exact Prod.ext hm (add_left_cancel h₀)
  exact hne ((key e₀).trans (key e₁).symm)

/-- Every pruned dense complex node below the pinned root has the finite
split, with colors defined on the whole label type (including outside support).
In particular both cells on the side tested by the score may be disordered
complex packets internally, with no minimum internal spacing. -/
theorem component_split [DecidableEq A]
    (S : Fin 4 → Finset A) (T : Finset E) (v : E → Fin 4 → A)
    (x y : Fin 4 → A → ℂ) (m b : E → ℂ) (axis : Bool → Fin 4) {N K : ℕ} {g w : ℝ}
    (hs : ∀ e ∈ T, ∀ i, v e i ∈ S i)
    (hp : ∀ i l, i ≠ l → Set.InjOn (fun e => (v e i, v e l)) (T : Set E))
    (hinc : ∀ e ∈ T, ∀ i, y i (v e i) = m e * x i (v e i) + b e)
    (hdx : ∀ e ∈ T, ∀ k, jump x v e k ≠ 0)
    (hpinned : ∀ e ∈ T, Oriented x v axis e)
    (hnear : ∀ k j j' a, a ∈ S (slot k j) → ∀ a', a' ∈ S (slot k j') →
      ‖x (slot k j) a - x (slot k j') a'‖ ≤ w)
    (hfar : ∀ jr jb a, a ∈ S (slot false jr) → ∀ a', a' ∈ S (slot true jb) →
      g ≤ ‖x (slot false jr) a - x (slot true jb) a'‖)
    (hline : Set.InjOn (fun e => (m e, b e)) (T : Set E)) (hT : 2 ≤ T.card)
    (hmax : ∀ i, (S i).card ≤ N) (hdeg : ∀ i, ∀ a ∈ S i, N ≤ K * (T.filter fun e => v e i = a).card)
    (hg : 0 < g) (hsm : 128 * (12*(K : ℝ)+1) * w ≤ g) :
    ∃ c : Fin 4 → A → Fin (4*N+1), Split S T v N K c := by
  classical
  obtain ⟨e₀, he₀, e₁, he₁, hne⟩ := Finset.one_lt_card.mp hT
  let t₀ : ↥T := ⟨e₀, he₀⟩
  let t₁ : ↥T := ⟨e₁, he₁⟩
  let dflt (i : Fin 4) : ↥(S i) := ⟨v e₀ i, hs e₀ he₀ i⟩
  have hN : 0 < N := (Finset.card_pos.mpr ⟨(dflt 0).val, (dflt 0).property⟩).trans_le (hmax 0)
  let D : ComplexSplit.System (Site S) ↥T := {
    side := fun p => side p.1
    x := fun p => x p.1 p.2
    y := fun p => y p.1 p.2
    pt := mark hs
    m := fun e => m e
    b := fun e => b e
    side_pt := fun _ k j => side_slot k j
    mark := fun e _ _ => hinc _ e.property _ }
  have hpt (e : ↥T) (k j : Bool) : D.pt e k j = mark hs e k j := rfl
  have hw : 0 ≤ w := by
    simpa using hnear false false false _ (dflt 0).property _ (dflt 0).property
  have hclose (u z : Site S) (heq : D.side u = D.side z) : ‖D.x u - D.x z‖ ≤ w := by
    rcases u with ⟨i,a,ha⟩; rcases z with ⟨l,z,hz⟩
    obtain ⟨k,j,rfl⟩ := exists_slot i; obtain ⟨k',j',rfl⟩ := exists_slot l
    change side (slot k j) = side (slot k' j') at heq
    simp only [side_slot] at heq; subst k'; exact hnear k j j' a ha z hz
  have hsep (u z : Site S) (hne : D.side u ≠ D.side z) : g ≤ ‖D.x u-D.x z‖ := by
    rcases u with ⟨i,a,ha⟩; rcases z with ⟨l,z,hz⟩
    obtain ⟨k,j,rfl⟩ := exists_slot i; obtain ⟨k',j',rfl⟩ := exists_slot l
    change side (slot k j) ≠ side (slot k' j') at hne
    simp only [side_slot] at hne
    cases k <;> cases k' <;> try contradiction
    · exact hfar _ _ _ ha _ hz
    · rw [norm_sub_rev]; exact hfar _ _ _ hz _ ha
  have hV := site_card_le hmax
  have hpool (p : Site S) :
      Fintype.card (Site S) ≤ (4*K) * (Finset.univ.filter (D.sameGraph.Adj p)).card := by
    rcases p with ⟨i, a, ha⟩
    obtain ⟨k, j, rfl⟩ := exists_slot i
    rw [Nat.mul_assoc]
    exact hV.trans (Nat.mul_le_mul_left 4 ((hdeg _ a ha).trans
      (Nat.mul_le_mul_left K (fiber_le_neighbors hs hp D hpt k j a ha))))
  have hD (u z : Site S) (h : D.sameGraph.Reachable u z) : (D.sameGraph.dist u z : ℝ) ≤ 12*K := by
    have h' := GeoSplit.dist_le_three D.sameGraph (4*K) hpool h
    exact_mod_cast (show D.sameGraph.dist u z ≤ 12*K by omega)
  have dnx (e : ↥T) (k : Bool) : D.x (D.pt e k true)-D.x (D.pt e k false) ≠ 0 := hdx _ e.property k
  have nonflat := nonflat_of_distinct D dnx t₀ t₁ (fun h => hne (hline he₀ he₁ h))
  obtain ⟨k, q, lo, a, σ, hq, hlo, ha, hneq, hsign⟩ := D.split hg hw (by positivity : (0:ℝ) ≤ 12*K)
    hsep hclose hD hsm (fun l => D.pt t₀ l false) (fun l => D.side_pt t₀ l false) nonflat axis dnx
    (fun e k => hpinned _ e.property k)
  obtain ⟨enc⟩ := component_embedding D.sameGraph hV
  let tag : Site S → Fin (4*N+1) := enc ∘ D.sameGraph.connectedComponentMk
  let c := pull dflt tag
  have same := color_eq hs D hpt dflt enc
  have large := large_of_edge_eq hs hp hdeg hN same
  refine ⟨c, fun e he k => same e he k false true, pull_covers dflt tag, large, ?_⟩
  refine ⟨k, tag a, tag q, tag lo, pull dflt σ,
    pull_hits dflt tag hN large (!k) a ha, pull_hits dflt tag hN large k q hq,
    pull_hits dflt tag hN large k lo hlo, fun h => hneq (enc.injective h), ?_⟩
  intro e he hI
  let t : ↥T := ⟨e, he⟩
  have decode (l : Bool) (p : Site S) (hc : c (slot l false) (v e (slot l false)) = tag p) :
      D.sameGraph.connectedComponentMk (D.pt t l false) = D.sameGraph.connectedComponentMk p :=
    enc.injective ((pull_pt hs D hpt dflt tag t l false).symm.trans hc)
  have signs := hsign t (decode (!k) a hI)
  have valσ (j : Bool) := pull_pt hs D hpt dflt σ t (!k) j
  constructor
  · intro hJ; rw [valσ false, valσ true]; exact signs.1 (decode k q hJ)
  · intro hJ; rw [valσ true, valσ false]; exact signs.2 (decode k lo hJ)

/-- A global choice of angular labels and an exact geometry callback for
*all* descendants in the density induction. Only edgewise membership in
root packets is needed. The supporting label sets used later may be arbitrary. -/
theorem hereditary [DecidableEq A] (T₀ : Finset E) (v : E → Fin 4 → A)
    (p : Fin 4 → A → ℂ × ℂ) (l : E → ℂ × ℂ) (o : Bool → ℂ) (K : ℕ) {r L : ℝ}
    (hr : 0 ≤ r) (hL : 0 < L) (gap : L ≤ dist (o false) (o true)) (hw : 512*(12*(K:ℝ)+1)*r ≤ L)
    (hin : ∀ e ∈ T₀, ∀ i, (p i (v e i)).2 = (l e).1 * (p i (v e i)).1 + (l e).2)
    (line : Set.InjOn l (T₀ : Set E))
    (pair : ∀ i j, i ≠ j → Set.InjOn (fun e => (v e i,v e j)) (T₀ : Set E))
    (distinct : ∀ e ∈ T₀, ∀ k, p (slot k true) (v e (slot k true)) ≠ p (slot k false) (v e (slot k false)))
    (disk : ∀ e ∈ T₀, ∀ k j, dist (p (slot k j) (v e (slot k j))).1 (o k) ≤ r) :
    ∃ B : Finset E, B ⊆ T₀ ∧ T₀.card ≤ 16*B.card ∧
      ∀ (S : Fin 4 → Finset A) (T : Finset E) (N : ℕ), T ⊆ B → 2 ≤ T.card → (∀ i,(S i).card ≤ N) →
        (∀ e ∈ T, ∀ i, v e i ∈ S i) → (∀ i, ∀ a ∈ S i, N ≤ K * (T.filter fun e => v e i = a).card) →
        ∃ c : Fin 4 → A → Fin (4*N+1), Split S T v N K c := by
  classical
  let x (i : Fin 4) (a : A) := (p i a).1
  let y (i : Fin 4) (a : A) := (p i a).2
  obtain ⟨axis,B,hB,hsize,hax⟩ := pin x v T₀
  use B,hB,hsize; intro S T N hT card mx inc deg
  have sub := hT.trans hB
  have ne : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨e₀,h₀⟩ := ne
  have pos : 0 < N := (Finset.card_pos.mpr ⟨_,inc e₀ h₀ 0⟩).trans_le (mx _)
  have all k j a (ha : a ∈ S (slot k j)) : dist (x (slot k j) a) (o k) ≤ r := by
    obtain ⟨e,he⟩ := nonempty_of_mass pos (deg _ a ha)
    obtain ⟨he,hea⟩ := Finset.mem_filter.mp he
    rw [←hea]; exact disk e (sub he) k j
  apply component_split S T v x y (Prod.fst ∘ l) (Prod.snd ∘ l) axis (g:=L/2) (w:=2*r) inc
    (fun i j h => (pair i j h).mono sub) (fun e h => hin e (sub h))
  · intro e he k hj
    have hx := sub_eq_zero.mp hj
    dsimp only [x] at hx
    exact distinct e (sub he) k (Prod.ext hx (by rw [hin e (sub he),hin e (sub he),hx]))
  · exact fun e he => hax e (hT he)
  · intro k j j' a ha a' ha'
    rw [←dist_eq_norm]; linarith [dist_triangle_right (x (slot k j) a) (x (slot k j') a') (o k),all k j a ha,all k j' a' ha']
  · intro j j' a ha a' ha'; rw [←dist_eq_norm]
    have h := dist_triangle4 (o false) (x (slot false j) a) (x (slot true j') a') (o true)
    rw [dist_comm (o false) (x _ a)] at h
    nlinarith [all false j a ha,all true j' a' ha', show 0 ≤ (K : ℝ)*r by positivity]
  · exact line.mono sub
  · exact card
  · exact mx
  · exact deg
  · positivity
  · linarith

end
end Erdos101.ComplexNode7



