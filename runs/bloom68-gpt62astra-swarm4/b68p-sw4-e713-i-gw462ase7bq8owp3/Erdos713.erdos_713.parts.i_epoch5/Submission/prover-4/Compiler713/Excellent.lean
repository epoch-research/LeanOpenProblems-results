import Submission.Compiler713.Tail
import Submission.Compiler713.PinnedDefs

/-! # Nonexcellent corner pairs and robustness
High-codegree nonexcellent pairs have small *weighted degree at each second
endpoint*. A nonrobust terminal pair has a bounded interior cover; away from
it, any two distinct corners must be nonexcellent. Interchanging the square
diagonals then bounds the nonrobust codegree second moment in every graph. -/

open Finset SimpleGraph
open scoped Classical
namespace Compiler713

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The true codegree as a cardinality; diagonal exclusion is made at the pair set. -/
abbrev co (p : V×V) := (common G p.1 p.2).card

/-- Candidate first pin interiors next to `z`: each is different from `s` and
has at least `H` common neighbors with `s`. -/
abbrev fruitful (H : ℕ) (z s : V) := (G.neighborFinset z).filter (fun q => q≠s ∧ H≤(common G q s).card)

/-- A productive helper has at least `H` such labels available. Adjacency to
`s` when this is used as a helper is supplied by `z ∈ common G r s`. -/
abbrev productive (H : ℕ) (z s : V) : Prop := H ≤ (fruitful G H z s).card

/-- Excellence is oriented: the productive helper touches the first corner,
while its pins end at the second. -/
def excellent (H : ℕ) (r s : V) : Prop := H≤((common G r s).filter (fun z => H≤(fruitful G H z s).card)).card

theorem excellent_iff (H : ℕ) (r s : V) : excellent G H r s ↔
    H ≤ ((common G r s).filter fun z => productive G H z s).card := by
  rfl

theorem common_card_le_snd (p : V×V) : co G p ≤ G.degree p.2 :=
  (card_le_card inter_subset_right).trans_eq (G.card_neighborFinset_eq_degree _)

theorem wedge_le (P : Finset (V×V)) : (∑ p∈P, co G p) ≤ ∑ v, (G.degree v)^2 := by
  let r (p : V×V) (l : V) := G.Adj p.1 l ∧ G.Adj p.2 l
  have e (p : V×V) : common G p.1 p.2 = univ.filter (r p) := by ext l; simp [r]
  simp only [co,e]; rw [sum_counts_flip]
  apply sum_le_sum
  intro l _
  calc
    _ ≤ (G.neighborFinset l ×ˢ G.neighborFinset l).card := card_le_card (fun p hp =>
      mem_product.mpr ⟨(G.mem_neighborFinset _ _).mpr (mem_filter.mp hp).2.1.symm,
        (G.mem_neighborFinset _ _).mpr (mem_filter.mp hp).2.2.symm⟩)
    _ = _ := by simp [pow_two]

/-- Exact per-endpoint bound: the obstruction rules out many medium pairs
locally, not just after randomizing the endpoint. -/
theorem nonexcellent_at (H : ℕ) (s : V) (A : Finset V)
    (hA : ∀ r∈A, r≠s ∧ 2*H≤(common G r s).card ∧ ¬excellent G H r s) :
    (∑ r∈A, (common G r s).card) ≤ 2*H*G.degree s := by
  classical
  let W := (G.neighborFinset s).filter (fun z => ¬H≤(fruitful G H z s).card)
  have count (r) (hr : r∈A) : (common G r s).card ≤ 2*(W.filter (G.Adj r)).card := by
    obtain ⟨_,hc,hnot⟩ := hA _ hr
    have hn : ((common G r s).filter (fun z => H≤(fruitful G H z s).card)).card < H := lt_of_not_ge hnot
    have hf : (common G r s).filter (fun z => ¬H≤(fruitful G H z s).card) = W.filter (G.Adj r) := by
      ext z; simp [W,and_assoc,and_left_comm,and_comm]
    have h := card_filter_add_card_filter_not (s:=common G r s) (fun z => H≤(fruitful G H z s).card)
    rw [hf] at h; omega
  calc
    _ ≤ ∑ r∈A, 2*(W.filter (G.Adj r)).card := sum_le_sum count
    _ = 2*∑ z∈W, (A.filter (fun r => G.Adj r z)).card := by rw [←mul_sum,sum_counts_flip]
    _ ≤ 2*∑ _z∈W,H := Nat.mul_le_mul_left _ (sum_le_sum fun z hz => by
      apply (card_le_card (show A.filter (fun r => G.Adj r z) ⊆ fruitful G H z s from ?_)).trans
      · exact (lt_of_not_ge (mem_filter.mp hz).2).le
      · intro r hr
        obtain ⟨hr,ha⟩ := mem_filter.mp hr
        obtain ⟨hs,hc,_⟩ := hA _ hr
        exact mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr ha.symm,hs,by omega⟩)
    _ ≤ _ := by
      have hW : W.card ≤ G.degree s := (card_filter_le ..).trans_eq (G.card_neighborFinset_eq_degree _)
      simpa [mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul_right (2*H) hW

private theorem sum_slices (P : Finset (V×V)) (f : V×V → ℕ) :
    (∑ z∈P,f z) = ∑ s, ∑ r∈univ.filter (fun r => (r,s)∈P), f (r,s) := by
  calc
    _ = ∑ z : V×V, if z∈P then f z else 0 := by rw [←sum_filter]; simp
    _ = _ := by rw [Fintype.sum_prod_type,sum_comm]; simp only [sum_filter]

/-- Codegree itself is symmetric, unlike excellence. -/
theorem co_swap (r s : V) : co G (r,s) = co G (s,r) :=
  congrArg Finset.card (inter_comm ..)

/-- The symmetric corner graph at an integer threshold. A pair is removed if
*either* orientation is excellent; it is not enough to test just one. -/
def macroGraph (H m : ℕ) : SimpleGraph V where
  Adj r s := r ≠ s ∧ m ≤ co G (r,s) ∧ ¬excellent G H r s ∧ ¬excellent G H s r
  symm := ⟨fun r s h => ⟨h.1.symm, h.2.1.trans_eq (co_swap G r s), h.2.2.2, h.2.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

@[simp] theorem macroGraph_adj {H m : ℕ} {r s : V} : (macroGraph G H m).Adj r s ↔
    r ≠ s ∧ m ≤ co G (r,s) ∧ ¬excellent G H r s ∧ ¬excellent G H s r := Iff.rfl

noncomputable instance macroGraphDecidableAdj (H m : ℕ) : DecidableRel (macroGraph G H m).Adj :=
  fun r s => decidable_of_iff' _ (macroGraph_adj G (H:=H) (m:=m) (r:=r) (s:=s))

/-- The weighted degree at each *fixed* endpoint of the corner graph. -/
theorem macroGraph_degree_mul_le (H m : ℕ) [DecidableRel (macroGraph G H m).Adj]
    (hm : 2*H ≤ m) (s : V) : m * (macroGraph G H m).degree s ≤ 2*H*G.degree s := by
  let A := (macroGraph G H m).neighborFinset s
  have prof (r) (hr : r ∈ A) := (macroGraph_adj G).mp
    (((macroGraph G H m).mem_neighborFinset s r).mp hr).symm
  calc
    _ = ∑ _r ∈ A, m := by simp [A,mul_comm]
    _ ≤ ∑ r ∈ A, co G (r,s) := sum_le_sum fun r hr => (prof r hr).2.1
    _ ≤ _ := nonexcellent_at G H s A fun r hr =>
      ⟨(prof r hr).1, hm.trans (prof r hr).2.1, (prof r hr).2.2.1⟩

/-- Macroscopic means codegree at least `γ√n`, without rounding the test
on the (integer) codegree. -/
noncomputable abbrev Jgamma (H : ℕ) (γ : ℝ) : SimpleGraph V :=
  macroGraph G H ⌈γ * Real.sqrt (Fintype.card V)⌉₊

@[simp] theorem Jgamma_adj {H : ℕ} {γ : ℝ} {r s : V} : (Jgamma G H γ).Adj r s ↔
    r ≠ s ∧ γ * Real.sqrt (Fintype.card V) ≤ (co G (r,s) : ℝ) ∧
      ¬excellent G H r s ∧ ¬excellent G H s r := by rw [macroGraph_adj,Nat.ceil_le]

/-- Sharp scale cancellation: no enumeration of neighbors and no residual
factor of `√n` or ceiling error in the degree bound. -/
theorem Jgamma_degree_le (H : ℕ) (γ D : ℝ) [DecidableRel (Jgamma G H γ).Adj]
    (hγ : 0 < γ) (hcut : 2*(H : ℝ) ≤ γ * Real.sqrt (Fintype.card V))
    (deg : ∀ v, (G.degree v : ℝ) ≤ D * Real.sqrt (Fintype.card V)) (s : V) :
    ((Jgamma G H γ).degree s : ℝ) ≤ 2*H*D/γ := by
  let _ : Nonempty V := ⟨s⟩
  let q := Real.sqrt (Fintype.card V)
  let m := ⌈γ*q⌉₊
  have hq : 0 < q := Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos (α:=V))
  have hm : γ*q ≤ (m : ℝ) := Nat.le_ceil _
  have hbound : 2*H ≤ m := by exact_mod_cast hcut.trans hm
  have hdeg : (m : ℝ) * (Jgamma G H γ).degree s ≤ (2*(H : ℝ)) * G.degree s := by
    exact_mod_cast macroGraph_degree_mul_le G H m hbound s
  apply (le_div_iff₀ hγ).2
  apply (mul_le_mul_iff_left₀ hq).mp
  calc
    _ = (γ*q) * (Jgamma G H γ).degree s := by ring
    _ ≤ (m : ℝ) * (Jgamma G H γ).degree s := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _)
    _ ≤ _ := hdeg
    _ ≤ (2*(H : ℝ)) * (D*q) := mul_le_mul_of_nonneg_left (deg s) (by positivity)
    _ = _ := by ring

/-- Uniform maximum-degree version of the macroscopic corner bound, valid
as soon as `γ√n ≥ 2H`. Includes the empty host. -/
theorem Jgamma_maxDegree_le (H : ℕ) (γ D : ℝ) [DecidableRel (Jgamma G H γ).Adj]
    (hγ : 0 < γ) (hD : 0 ≤ D) (hcut : 2*(H : ℝ) ≤ γ * Real.sqrt (Fintype.card V))
    (deg : ∀ v, (G.degree v : ℝ) ≤ D * Real.sqrt (Fintype.card V)) :
    ((Jgamma G H γ).maxDegree : ℝ) ≤ 2*H*D/γ := by
  cases isEmpty_or_nonempty V with
  | inl h => simp; positivity
  | inr h =>
    obtain ⟨s,hs⟩ := (Jgamma G H γ).exists_maximal_degree_vertex
    rw [hs]
    exact Jgamma_degree_le G H γ D hγ hcut deg s

/-- In the mesoscopic range, use `m` rather than the maximum degree in
the second-moment estimate, after the per-endpoint nonexcellent charge. -/
theorem nonexcellent_meso_squares (H m : ℕ) (E : Finset (V×V))
    (hE : ∀ p∈E, p.1 ≠ p.2 ∧ 2*H ≤ co G p ∧ co G p ≤ m ∧ ¬excellent G H p.1 p.2) :
    (∑ p∈E, (co G p)^2) ≤ 2*H*m*(∑ v, G.degree v) := by
  classical
  rw [sum_slices,mul_sum]
  apply sum_le_sum
  intro s _
  let A := univ.filter fun r => (r,s) ∈ E
  have prof (r) (hr : r ∈ A) := hE (r,s) (mem_filter.mp hr).2
  calc
    _ ≤ ∑ r∈A, m * co G (r,s) := sum_le_sum fun r hr => by
      rw [pow_two]; exact Nat.mul_le_mul_right _ (prof r hr).2.2.1
    _ = m * ∑ r∈A, co G (r,s) := (mul_sum ..).symm
    _ ≤ m * (2*H*G.degree s) := Nat.mul_le_mul_left _
      (nonexcellent_at G H s A fun r hr => ⟨(prof r hr).1, (prof r hr).2.1, (prof r hr).2.2.2⟩)
    _ = _ := by ring

/-- The full nonexcellent square count in every simple graph. -/
theorem nonexcellent_squares (H : ℕ) (E : Finset (V×V))
    (hE : ∀ p∈E, p.1≠p.2 ∧ ¬excellent G H p.1 p.2) :
    (∑ p∈E, (co G p)^2) ≤ (4*H)*∑ v, (G.degree v)^2 := by
  classical
  let high := E.filter (fun p => 2*H≤co G p)
  let lo := E \ high
  have h0 (p) (hp:p∈lo) : (co G p)^2 ≤2*H*co G p := by
    have hno := (mem_sdiff.mp hp).2
    have hx : ¬2*H≤co G p := fun h => hno (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,h⟩)
    rw [pow_two]; exact Nat.mul_le_mul_right _ (lt_of_not_ge hx).le
  have hlo : (∑ p∈lo,(co G p)^2) ≤ 2*H*∑ v,(G.degree v)^2 := calc
    _ ≤ ∑ p∈lo,2*H*co G p := sum_le_sum h0
    _ ≤ _ := by rw [←mul_sum]; exact Nat.mul_le_mul_left _ (wedge_le G lo)
  have hh : (∑ p∈high,(co G p)^2) ≤ 2*H*∑ v,(G.degree v)^2 := by
    rw [sum_slices, mul_sum]
    apply sum_le_sum
    intro s _
    let A := univ.filter fun r => (r,s)∈high
    have hs := nonexcellent_at G H s A (fun r hr => by
      obtain ⟨he,hc⟩ := mem_filter.mp (mem_filter.mp hr).2
      exact ⟨(hE _ he).1,hc,(hE _ he).2⟩)
    calc
      _ ≤ ∑ r∈A,G.degree s * co G (r,s) := sum_le_sum (fun r _ => by
        rw [pow_two]; exact Nat.mul_le_mul_right _ (common_card_le_snd G (r,s)))
      _ ≤ G.degree s * (2*H*G.degree s) := by rw [←mul_sum]; exact Nat.mul_le_mul_left _ hs
      _ = _ := by ring
  have hsplit : (∑ p∈lo,(co G p)^2) + (∑ p∈high,(co G p)^2)=∑ p∈E, (co G p)^2 := by
    rw [←sum_union (sdiff_disjoint : Disjoint lo high),sdiff_union_of_subset (filter_subset ..)]
  nlinarith

private theorem pick_in {V : Type*} (S : Finset V) (k : ℕ) (hk : k ≤ S.card) :
    ∃ e : Fin k ↪ V, ∀ i, e i∈S := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin k) (β:=S) (by simpa using hk)
  exact ⟨e.trans (Function.Embedding.subtype _),fun i => (e i).property⟩

/-- An excellent pair of free, distinct common corners makes an actual fresh
pinned bus on the prescribed terminals. All additional labels avoid `Z`.
This statement allows an arbitrary `u` and arbitrary prefix `Z`. -/
theorem bus_of_excellent_fixed {H u : ℕ} {a b r s : V}
    (har : G.Adj a r) (hbr : G.Adj b r) (has : G.Adj a s) (hbs : G.Adj b s)
    (hrs : r≠s) (ex : excellent G H r s) (Z : Finset V) (hr : r∉Z) (hs : s∉Z)
    (size : Z.card+3+2*u < H) :
    ∃ f : Bus u → V, BusFlags G a b f ∧ Function.Injective f ∧
      f (.corner false) = r ∧ f (.corner true) = s ∧ ∀ k, f k∉Z := by
  classical
  let W := (common G r s).filter (fun z => H≤(fruitful G H z s).card)
  have hw : 0<(W \ Z).card := by
    have h := card_le_card_sdiff_add_card (s:=W) (t:=Z)
    change H≤W.card at ex; omega
  obtain ⟨w,hw⟩ := card_pos.mp hw
  obtain ⟨hw,hwn⟩ := mem_sdiff.mp hw
  obtain ⟨hwrs,hprod⟩ := mem_filter.mp hw
  have hwr := (G.mem_neighborFinset _ _).mp (mem_inter.mp hwrs).1
  have hws := (G.mem_neighborFinset _ _).mp (mem_inter.mp hwrs).2
  let C := insert r (insert s (insert w Z))
  have hC : C.card ≤Z.card+3 := by
    have h1 := card_insert_le w Z
    have h2 := card_insert_le s (insert w Z)
    have h3 := card_insert_le r (insert s (insert w Z))
    change _ ≤ _ at h3; change (insert r (insert s (insert w Z))).card≤_; omega
  let M := fruitful G H w s \ C
  have hM : u≤M.card := by have h := card_le_card_sdiff_add_card (s:=fruitful G H w s) (t:=C); change _≤M.card+_ at h; omega
  obtain ⟨m,hm⟩ := pick_in M u hM
  have hmc (i) : m i∉C := (mem_sdiff.mp (hm i)).2
  have hma (i) : G.Adj w (m i) := (G.mem_neighborFinset _ _).mp (mem_filter.mp (mem_sdiff.mp (hm i)).1).1
  have hcc (i) : H≤(common G (m i) s).card := (mem_filter.mp (mem_sdiff.mp (hm i)).1).2.2
  let C' := C ∪ (univ.image m)
  have hC' : C'.card≤Z.card+3+u := by
    have him : ((univ : Finset (Fin u)).image m).card ≤u := by simpa using (card_image_le (s:=univ) (f:=m))
    exact (card_union_le ..).trans (Nat.add_le_add hC him)
  let Q (i : Fin u) (z : Unit → V) := z ()∈ common G (m i) s
  have supply (i : Fin u) (T : Finset V) (hT : T.card ≤ C'.card + Fintype.card (Fin u)*Fintype.card Unit) :
      ∃ z:Unit → V, Q i z ∧ Function.Injective z ∧ ∀ j,z j∉T := by
    have h := card_le_card_sdiff_add_card (s:=common G (m i) s) (t:=T)
    have := hcc i
    simp at hT
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (common G (m i) s \ T).card by omega)
    exact ⟨fun _ => v,(mem_sdiff.mp hv).1,fun _ _ _ => Subsingleton.elim _ _,fun _ => (mem_sdiff.mp hv).2⟩
  obtain ⟨z,hz,hi,hn⟩ := greedy_reservations C' Q supply
  let pos : Bus u → V
    | .corner false => r
    | .corner true => s
    | .helper => w
    | .midL i => m i
    | .midP i => z i ()
  have zc (i : Fin u) : z i ()∉C := fun h => hn i () (mem_union_left _ h)
  have zm (i j : Fin u) : z i () ≠ m j := fun h => hn i () (h ▸ mem_union_right _ (mem_image_of_mem _ (mem_univ j)))
  have zi : Function.Injective (fun i : Fin u => z i ()) := fun i j h => congrArg Prod.fst
    (hi (a₁:=(i,())) (a₂:=(j,())) h)
  have wr : w≠r := hwr.ne.symm
  have ws : w≠s := hws.ne.symm
  have mn (i : Fin u) : m i ≠ r ∧ m i ≠ s ∧ m i ≠ w ∧ m i∉Z := by simpa [C] using hmc i
  have zn (i : Fin u) : z i () ≠ r ∧ z i () ≠ s ∧ z i () ≠ w ∧ z i ()∉Z := by simpa [C] using zc i
  refine ⟨pos,?_,?_,rfl,rfl,?_⟩
  · refine ⟨?_,?_,hwr.symm,hma,?_,?_⟩
    · rintro (_|_) <;> assumption
    · rintro (_|_) <;> assumption
    · exact fun i => ((G.mem_neighborFinset _ _).mp (mem_inter.mp (hz i)).1).symm
    · exact fun i => ((G.mem_neighborFinset _ _).mp (mem_inter.mp (hz i)).2).symm
  · intro i j h
    have zinj : ∀ a b : Fin u, z a ()=z b ()→a=b := fun _ _ h => zi h
    have mi : ∀ a b : Fin u, m a=m b→a=b := fun _ _ h => m.injective h
    cases i <;> cases j
    all_goals try casesm* Bool
    all_goals dsimp only [pos] at h
    all_goals grind only
  · rintro (_|_|i|i)
    · casesm Bool <;> assumption
    · exact hwn
    · exact (mn i).2.2.2
    · exact (zn i).2.2.2

/-- The unpinned projection used by the robustness/transversal estimate. -/
theorem bus_of_excellent {H u : ℕ} {a b r s : V}
    (har : G.Adj a r) (hbr : G.Adj b r) (has : G.Adj a s) (hbs : G.Adj b s)
    (hrs : r≠s) (ex : excellent G H r s) (Z : Finset V) (hr : r∉Z) (hs : s∉Z)
    (size : Z.card+3+2*u < H) :
    ∃ f : Bus u → V, BusFlags G a b f ∧ Function.Injective f ∧ ∀ k, f k∉Z := by
  obtain ⟨f, edges, inj, _, _, fresh⟩ :=
    bus_of_excellent_fixed G har hbr has hbs hrs ex Z hr hs size
  exact ⟨f, edges, inj, fresh⟩

/-- Every square on excellent **prescribed** corners is open. Both terminals
are reserved in addition to the forbidden set, even if the latter is empty;
no bus vertex can accidentally consume one of them. -/
theorem openKernel_of_excellent {u B H : ℕ} {a b r s : V}
    (q : PinnedSquare G a b r s) (ex : excellent G H r s) (room : B+5+2*u < H) :
    OpenKernel G u B a b r s := by
  classical
  refine ⟨q.hp, ?_⟩
  intro F hF hr hs
  let Z := insert a (insert b F)
  have hZ : Z.card ≤ B+2 := by
    have := card_insert_le a (insert b F)
    have := card_insert_le b F
    dsimp only [Z]; omega
  have hrZ : r ∉ Z := by simp [Z, q.hr.ne.symm, q.pr.ne.symm, hr]
  have hsZ : s ∉ Z := by simp [Z, q.hs.ne.symm, q.ps.ne.symm, hs]
  obtain ⟨f, edges, inj, rpos, spos, clean⟩ := bus_of_excellent_fixed G
    q.hr q.pr q.hs q.ps q.rs ex Z hrZ hsZ (u:=u) (by omega)
  refine ⟨f, edges, inj, rpos, spos, ?_⟩
  intro i
  have hn : f i ≠ a ∧ f i ≠ b ∧ f i ∉ F := by simpa [Z, not_or] using clean i
  exact ⟨hn.2.2, hn.1, hn.2.1⟩

/-- The formulation with both distinct terminals taken in the common set of
`r,s`. Looplessness supplies the cross-role inequalities automatically. -/
theorem openKernel_of_mem_common {u B H : ℕ} {a b r s : V}
    (hab : a ≠ b) (hrs : r ≠ s) (ha : a ∈ common G r s) (hb : b ∈ common G r s)
    (ex : excellent G H r s) (room : B+5+2*u < H) : OpenKernel G u B a b r s := by
  have ha' : G.Adj r a ∧ G.Adj s a := by simpa using ha
  have hb' : G.Adj r b ∧ G.Adj s b := by simpa using hb
  exact openKernel_of_excellent G
    ⟨hab,hrs,ha'.1.symm,hb'.1.symm,ha'.2.symm,hb'.2.symm⟩ ex room

/-- A symmetric predicate on ordered square diagonals. -/
private abbrev opposite (p q : V×V) := q.1∈common G p.1 p.2 ∧ q.2∈common G p.1 p.2

private theorem opposite_swap {p q : V×V} (h : opposite G p q) : opposite G q p := by
  obtain ⟨a,b⟩ := p; obtain ⟨c,d⟩ := q
  simpa [opposite,G.adj_comm c a,G.adj_comm d a,G.adj_comm c b,G.adj_comm d b,
    and_assoc,and_comm,and_left_comm] using h

/-- If each terminal diagonal p has ≤K labels covering all squares on p
except for a fixed set E of opposite corner diagonals, the second-moment
contribution on P is bounded by that on E plus (2K+1) wedge masses. -/
theorem squares_blocked (P E : Finset (V×V)) {K : ℕ}
    (cover : ∀ p∈P, ∃ Z : Finset V, Z.card≤K ∧ (common G p.1 p.2 \ Z).offDiag ⊆ E) :
    (∑ p∈P, (co G p)^2) ≤ (2*K+1)*(∑ p∈P,co G p) + ∑ q∈E,(co G q)^2 := by
  classical
  have localb (p) (hp : p∈P) : (co G p)^2 ≤ (2*K+1)*co G p + (E.filter (opposite G p)).card := by
    obtain ⟨Z,hz,hE⟩ := cover p hp
    let N := common G p.1 p.2
    let U := N \ Z
    have hf : U.offDiag ⊆ E.filter (opposite G p) := by
      intro q hq
      obtain ⟨h1,h2,_⟩ := mem_offDiag.mp hq
      exact mem_filter.mpr ⟨hE hq, (mem_sdiff.mp h1).1, (mem_sdiff.mp h2).1⟩
    have hq := card_le_card hf
    rw [offDiag_card] at hq
    have hqs := Nat.sub_le_iff_le_add.mp hq
    have hU : U.card ≤ N.card := card_le_card sdiff_subset
    have hN : N.card ≤ U.card+K := (card_le_card_sdiff_add_card (s:=N) (t:=Z)).trans (Nat.add_le_add_left hz _)
    change N.card^2 ≤ (2*K+1)*N.card + _
    nlinarith [Nat.mul_le_mul_left N.card hN,Nat.mul_le_mul_left U.card hN,Nat.mul_le_mul_left K hU]
  have oppSum : ∑ p∈P,(E.filter (opposite G p)).card ≤ ∑ q∈E,(co G q)^2 := by
    rw [sum_counts_flip]
    apply sum_le_sum
    intro q _
    calc
      _ ≤ (common G q.1 q.2 ×ˢ common G q.1 q.2).card := card_le_card fun z hz =>
        mem_product.mpr (opposite_swap G (mem_filter.mp hz).2)
      _ = _ := by rw [card_product,pow_two]
  have hh := sum_le_sum localb
  rw [sum_add_distrib,←mul_sum] at hh
  omega

/-- All large second moments on nonrobust diagonals already cost only O(Σd²),
with no almost-regularity or S-freeness. This is stronger than O(eΔ). -/
theorem nonrobust_squares {K u : ℕ} (P : Finset (V×V))
    (hP : ∀ p∈P, ¬Robust G u K p.1 p.2) :
    (∑ p∈P, (co G p)^2) ≤ (2*K+1+4*(K+4+2*u))*(∑ v, (G.degree v)^2) := by
  classical
  let H := K+4+2*u
  let E := (univ : Finset (V×V)).filter fun q => q.1≠q.2 ∧ ¬excellent G H q.1 q.2
  have hb := squares_blocked G P E (K:=K) (by
    intro p hp
    have hn := hP p hp
    unfold Robust at hn
    push Not at hn
    obtain ⟨Z,hz,hn⟩ := hn
    refine ⟨Z,hz,?_⟩; intro q hq
    obtain ⟨h1,h2,hne⟩ := mem_offDiag.mp hq
    obtain ⟨h1,h1'⟩ := mem_sdiff.mp h1
    obtain ⟨h2,h2'⟩ := mem_sdiff.mp h2
    apply mem_filter.mpr; refine ⟨mem_univ _,hne,?_⟩
    intro he
    obtain ⟨f,hf,hi,hz'⟩ := bus_of_excellent G
      ((G.mem_neighborFinset _ _).mp (mem_inter.mp h1).1) ((G.mem_neighborFinset _ _).mp (mem_inter.mp h1).2)
      ((G.mem_neighborFinset _ _).mp (mem_inter.mp h2).1) ((G.mem_neighborFinset _ _).mp (mem_inter.mp h2).2)
      hne he Z h1' h2' (show Z.card+3+2*u<H by dsimp [H]; omega)
    obtain ⟨k,hk⟩ := hn f hf hi; exact hz' _ hk)
  have h1 := wedge_le G P
  have h2 := nonexcellent_squares G H E (fun p hp => (mem_filter.mp hp).2)
  calc
    _ ≤ _ := hb
    _ ≤ (2*K+1)*(∑ v,(G.degree v)^2) + (4*H)*(∑ v,(G.degree v)^2) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ h1) h2
    _ = _ := by rw [←Nat.add_mul]

omit [DecidableEq V] in
/-- Express the square-degree bound in terms of the ordinary edge count. -/
theorem degree_square_sum_le_edges (Δ : ℕ) (deg : ∀ v, G.degree v ≤ Δ) :
    (∑ v, (G.degree v)^2) ≤ 2*G.edgeFinset.card*Δ := by
  calc
    _ ≤ ∑ v, (G.degree v)*Δ := sum_le_sum fun v _ => by
      rw [pow_two]; exact Nat.mul_le_mul_left _ (deg v)
    _ = _ := by rw [←sum_mul,G.sum_degrees_eq_twice_card_edges]

/-- The `O(eΔ)` square mass of **all** nonexcellent oriented, distinct pairs;
no assumptions on the host order, freeness, or lower degrees. -/
theorem nonexcellent_squares_edges (H Δ : ℕ) (deg : ∀ v, G.degree v ≤ Δ)
    (E : Finset (V×V)) (hE : ∀ p∈E, p.1≠p.2 ∧ ¬excellent G H p.1 p.2) :
    (∑ p∈E, (co G p)^2) ≤ 8*H*G.edgeFinset.card*Δ := calc
  _ ≤ _ := nonexcellent_squares G H E hE
  _ ≤ 4*H*(2*G.edgeFinset.card*Δ) := Nat.mul_le_mul_left _ (degree_square_sum_le_edges G Δ deg)
  _ = _ := by ring

/-- Cover corollary in edge normalization. No degree/codegree condition is
placed on the terminal pairs (they need not even be off the diagonal). -/
theorem nonrobust_squares_edges {K u : ℕ} (Δ : ℕ) (deg : ∀ v, G.degree v ≤ Δ)
    (P : Finset (V×V)) (hP : ∀ p∈P, ¬Robust G u K p.1 p.2) :
    (∑ p∈P, (co G p)^2) ≤ 2*(2*K+1+4*(K+4+2*u))*G.edgeFinset.card*Δ := calc
  _ ≤ _ := nonrobust_squares G P hP
  _ ≤ (2*K+1+4*(K+4+2*u))*(2*G.edgeFinset.card*Δ) :=
    Nat.mul_le_mul_left _ (degree_square_sum_le_edges G Δ deg)
  _ = _ := by ring

namespace Bare

set_option maxRecDepth 16000 in
private theorem pinned_cutoff_val : K₀ = 2723 := by decide

set_option maxRecDepth 16000 in
/-- Full ordered, off-diagonal nonrobust mass for the actual 2723-vertex
graph. Here `e` is the ordinary number of edges, not a double count. -/
theorem nonrobust_square_mass_le :
    (∑ p ∈ (univ : Finset (V×V)).filter (fun p => p.1 ≠ p.2 ∧ ¬Robust G 57 K₀ p.1 p.2),
      (co G p)^2) ≤ 33622 * G.edgeFinset.card * G.maxDegree := by
  let P := (univ : Finset (V×V)).filter (fun p => p.1 ≠ p.2 ∧ ¬Robust G 57 K₀ p.1 p.2)
  have h := nonrobust_squares_edges (u:=57) (K:=K₀) G _ G.degree_le_maxDegree P
    (fun _ hp => (mem_filter.mp hp).2.2)
  have c : 2*(2*K₀+1+4*(K₀+4+2*57)) = 33622 := by rw [pinned_cutoff_val]
  rw [c] at h
  exact h

set_option maxRecDepth 16000 in
/-- Fixed corner kernels with the literal size-of-`S` budget. -/
theorem excellent_kernel {a b r s : V} (q : PinnedSquare G a b r s)
    (ex : excellent G 2843 r s) : OpenKernel G 57 K₀ a b r s :=
  openKernel_of_excellent G q ex (by rw [pinned_cutoff_val]; decide)

/-- Version for the enlarged forbidden set used by the dense-open compiler. -/
theorem excellent_kernel5000 {a b r s : V} (q : PinnedSquare G a b r s)
    (ex : excellent G 5120 r s) : OpenKernel G 57 5000 a b r s :=
  openKernel_of_excellent G q ex (by decide)


omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem symm_rob {u k : ℕ} {x y : V} (h : Robust G u k x y) : Robust G u k y x := by
  intro Z hz
  obtain ⟨f,hf,hi,hz⟩ := h Z hz
  exact ⟨f,⟨hf.yr,hf.xr,hf.wr,hf.wM,hf.zM,hf.zs⟩,hi,hz⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 800000 in
/-- FINITE quantitative UI for every high-codegree wedge, no minimum degree
or limit. No robustness hypotheses in this theorem. -/
theorem integer_tail (free : S.Free G) {M R Δ : ℕ} (hΔ : ∀v, G.degree v≤Δ)
    (hM : 0<M) (hR : 20000*M^8 ≤ R) :
    M * (∑ p∈(univ : Finset (V×V)).filter (fun p => p.1≠p.2 ∧ R≤co G p),co G p) ≤
      (4*Δ+14*M)*(∑ v,G.degree v) := by
  classical
  let U := (univ : Finset (V×V)).filter fun p => p.1≠p.2 ∧ R≤co G p
  let r (x y : V) := x≠y ∧ R≤(common G x y).card ∧ Robust G 57 K₀ x y
  let P := pairSet r univ univ
  have hpU : P ⊆ U := by
    intro p hp
    obtain ⟨h,hi,_⟩ := (mem_filter.mp hp).2
    exact mem_filter.mpr ⟨mem_univ _,h,hi⟩
  have hcom (a b : V) : common G a b=common G b a := inter_comm ..
  have hR' : 640*M^8≤R := (Nat.mul_le_mul_right _ (by decide : 640≤20000)).trans hR
  have d1 := robust_tail G free hΔ hM hR' r (fun {a b} h => show r b a from ⟨h.1.symm,
    (hcom a b) ▸ h.2.1, symm_rob G h.2.2⟩) (fun h => h.2)
  let Q := U \ P
  have d2 := nonrobust_squares G (u:=57) (K:=K₀) Q (fun p hp h => (mem_sdiff.mp hp).2 (by
    obtain ⟨hne,hc⟩ := (mem_filter.mp (mem_sdiff.mp hp).1).2
    exact mem_filter.mpr ⟨by simp, hne,hc,h⟩))
  have hk : 2*K₀+1+4*(K₀+4+2*57) ≤ 20000 := by decide
  have pow : M ≤ M^8 := Nat.le_self_pow (by decide) _
  have hr2 : M*(2*K₀+1+4*(K₀+4+2*57)) ≤ R := (Nat.mul_le_mul pow hk).trans (by simpa [Nat.mul_comm] using hR)
  have dr : R*∑ p∈Q,co G p ≤ ∑ p∈Q,(co G p)^2 := by
    rw [mul_sum]; apply sum_le_sum; intro p hp; rw [pow_two]
    exact Nat.mul_le_mul_right _ (mem_filter.mp (mem_sdiff.mp hp).1).2.2
  have dg : (∑ v,(G.degree v)^2) ≤ Δ*∑ v,G.degree v := by
    rw [mul_sum]; exact sum_le_sum (fun v _ => by rw [pow_two]; exact Nat.mul_le_mul_right _ (hΔ v))
  have ha : M*(∑ p∈Q,co G p) ≤ Δ*∑ v,G.degree v := by
    apply Nat.le_of_mul_le_mul_left (c:=2*K₀+1+4*(K₀+4+2*57)) _ (by positivity)
    calc
      _ = (M*(2*K₀+1+4*(K₀+4+2*57)))*(∑ p∈Q,co G p) := by ring
      _ ≤ R*(∑ p∈Q,co G p) := Nat.mul_le_mul_right _ hr2
      _ ≤ _ := dr.trans d2
      _ ≤ _ := Nat.mul_le_mul_left _ dg
  have hpSum : (∑ p∈Q,co G p) + (∑ p∈P, co G p)= ∑ p∈U,co G p := by
    rw [←sum_union (sdiff_disjoint : Disjoint Q P),sdiff_union_of_subset hpU]
  change M*(∑ p∈P,co G p) ≤ _ at d1
  change M*(∑ p∈U,co G p) ≤ _
  rw [←hpSum, Nat.mul_add]; nlinarith

end Bare
end Compiler713
