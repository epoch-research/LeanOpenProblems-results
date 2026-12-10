import Submission.NormLimit17
import Submission.Peel17
import Submission.PeelGeom17

/-! Hereditary terminal descent for a sequence (or class) of four-partite webs.
Every node is an actual nonempty subset of the marks of one genuine root.
The finite-dimensional geometry is used through the one local capacity fork. -/
set_option linter.unusedSectionVars false
namespace Erdos101.WebPeel17
open Finset NormLimit17

variable {R : Type*} (E : R → Type*) (P : R → Fin 4 → Type*)

/-- Finite role labels, primary events, and the protected complex secondary
realization data. There is deliberately no choice of a secondary chart or a
catalog in the input. A separate local fork is stated on their derived values. -/
structure Roots where
  pt : (r : R) → (i : Fin 4) → E r → P r i
  pair : ∀ r i j, i ≠ j → Function.Injective (fun e => (pt r i e, pt r j e))
  K : (r : R) → (Σ i, P r i) → Set ℂ
  compact : ∀ r q, IsCompact (K r q)
  fixed : (r : R) → (Σ i, P r i) → Prop
  target : (r : R) → (Σ i, P r i) → ℂ
  approx : ∀ r, Approximable (fun q : Σ i, P r i => fun e : E r => pt r q.1 e=q.2)
    (K r) (fixed r) (target r)

/-- Nonempty rooted event subset. -/
structure Node where
  root : R
  marks : Finset (E root)
  ne : marks.Nonempty

variable {E P}
variable [∀ r, Fintype (E r)] [∀ r i, Fintype (P r i)]
variable (D : Roots E P)

noncomputable def labels (x : Node E) (i : Fin 4) : Finset (P x.root i) := by
  classical exact x.marks.image (D.pt x.root i)

lemma mem_labels (x : Node E) (i : Fin 4) (e : x.marks) : D.pt x.root i e ∈ labels D x i := by
  classical exact Finset.mem_image_of_mem _ e.property

noncomputable def atSlot (x : Node E) (i : Fin 4) (e : x.marks) : labels D x i :=
  ⟨D.pt x.root i e, mem_labels D x i e⟩

noncomputable def vol (x : Node E) : ℝ := Real.sqrt ((∏ i, (labels D x i).card : ℕ) : ℝ)

lemma part_pos (x : Node E) (i : Fin 4) : 0 < (labels D x i).card :=
  card_pos.mpr ⟨_,mem_labels D x i ⟨x.ne.choose, x.ne.choose_spec⟩⟩

lemma vol_pos (x : Node E) : 0 < vol D x := Real.sqrt_pos.2 (Nat.cast_pos.2 (prod_pos fun i _ => part_pos D x i))

lemma pair_count (x : Node E) (i j : Fin 4) (h : i ≠ j) :
    x.marks.card ≤ (labels D x i).card * (labels D x j).card := by
  let g (e : x.marks) := (atSlot D x i e, atSlot D x j e)
  have hg : Function.Injective g := by
    intro a b hab
    apply Subtype.ext; apply D.pair x.root i j h
    exact Prod.ext (congrArg Subtype.val (congrArg Prod.fst hab)) (congrArg Subtype.val (congrArg Prod.snd hab))
  simpa [g] using Fintype.card_le_of_injective g hg

lemma count_le (x : Node E) : (x.marks.card : ℝ) ≤ vol D x := by
  have H := Nat.mul_le_mul (pair_count D x 0 1 (by decide)) (pair_count D x 2 3 (by decide))
  rw [vol, Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  rw [Fin.prod_univ_four]
  convert! (show (x.marks.card : ℝ)*(x.marks.card : ℝ) ≤
      ((labels D x 0).card:ℝ)*(labels D x 1).card*((labels D x 2).card*(labels D x 3).card) by exact_mod_cast H) using 1 <;> push_cast <;> ring

noncomputable def family : Peel17.Family (Node E) :=
  ⟨fun x => x.marks.card, vol D, vol_pos D, count_le D⟩

def Inc (x : Node E) (p : Σ i, P x.root i) (e : x.marks) : Prop :=
  D.pt x.root p.1 e=p.2

/-- Secondary layout for one chosen node. A singleton node carries arbitrary
dummy coordinates, but has no quality obligations and is never peeled. -/
structure Layout (x : Node E) extends Realization (Inc D x) where
  split : 2 ≤ x.marks.card → ∃ e f, center e ≠ center f
  sector : 2 ≤ x.marks.card → ∀ p, slope p ∈ D.K x.root p
  exact_slope : 2 ≤ x.marks.card → ∀ p, D.fixed x.root p → slope p = D.target x.root p

noncomputable def layout (x : Node E) : Layout D x := by
  classical
  by_cases big : 2 ≤ x.marks.card
  · haveI : Nontrivial x.marks := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_coe]; omega)
    have sub : Approximable (Inc D x) (D.K x.root) (D.fixed x.root) (D.target x.root) :=
      (D.approx x.root).restrict Subtype.val Subtype.val_injective id _ (fun _ _ h => h)
    let L := (residue_of_approx (Inc D x) _ (D.compact x.root) _ _ sub).some
    exact ⟨L.toRealization, fun _ => L.split, fun _ => L.sector, fun _ => L.exact_slope⟩
  · exact ⟨⟨fun _ => 0, fun _ => 0, fun _ => 0, by simp⟩,
      fun h => (big h).elim, fun h => (big h).elim, fun h => (big h).elim⟩

/-- `covered` are the distinct occupied child centers; `slice` works in the
original root labels, using the embedding of the node subtype. -/
noncomputable def covered (x : Node E) : Finset (ℂ × ℂ) := univ.image (layout D x).center
noncomputable def slice (x : Node E) (z : ℂ × ℂ) : Finset x.marks :=
  univ.filter (fun e => (layout D x).center e=z)

noncomputable def child (x : Node E) (z : covered D x) : Node E := by
  classical
  let m := (slice D x z).map (Function.Embedding.subtype (· ∈ x.marks))
  have ne : m.Nonempty := by
    obtain ⟨e,_,he⟩ := Finset.mem_image.mp z.property
    exact Finset.Nonempty.map (f := Function.Embedding.subtype (· ∈ x.marks)) (s := slice D x z) ⟨e,by simpa [slice] using he⟩
  exact ⟨x.root,m,ne⟩

lemma child_count (x : Node E) (z : covered D x) : (child D x z).marks.card = (slice D x z).card := by
  classical simp [child]

lemma child_partition (x : Node E) : ∑ z : covered D x, (child D x z).marks.card = x.marks.card := by
  classical
  simp only [child_count]
  rw [Finset.sum_coe_sort (covered D x) (fun z => (slice D x z).card)]
  simpa [covered,slice] using (Finset.card_eq_sum_card_fiberwise (s := (univ : Finset x.marks))
    (t := covered D x) (f := (layout D x).center) (fun _ he => Finset.mem_image_of_mem _ he)).symm

lemma child_smaller (x : Node E) (big : 2 ≤ x.marks.card) (z : covered D x) :
    (child D x z).marks.card < x.marks.card := by
  obtain ⟨e,f,h⟩ := (layout D x).split big
  rw [child_count, ← Fintype.card_coe x.marks]
  apply Finset.card_lt_card (Finset.filter_ssubset.2 ?_)
  by_cases he : (layout D x).center e=z
  · exact ⟨f,mem_univ _, fun hf => h (he.trans hf.symm)⟩
  · exact ⟨e,mem_univ _,he⟩

noncomputable def geom (x : Node E) (i : Fin 4) (p : P x.root i) : ℂ × ℂ :=
  ((layout D x).slope ⟨i,p⟩, (layout D x).offset ⟨i,p⟩)

noncomputable def bin (x : Node E) (i : Fin 4) (z : ℂ × ℂ) : Finset (labels D x i) :=
  univ.filter (fun q => z.2=(geom D x i q).1*z.1+(geom D x i q).2)

lemma bin_hit (x : Node E) (i : Fin 4) (e : x.marks) :
    atSlot D x i e ∈ bin D x i ((layout D x).center e) := by
  exact Finset.mem_filter.mpr ⟨mem_univ _, (layout D x).onRow ⟨i,D.pt _ i e⟩ e rfl⟩

lemma bin_fiber (x : Node E) (i : Fin 4) (e : x.marks) (p : labels D x i)
    (h : geom D x i p = geom D x i (D.pt _ i e)) : p ∈ bin D x i ((layout D x).center e) := by
  apply Finset.mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  rw [h]
  exact (layout D x).onRow ⟨i,D.pt _ i e⟩ e rfl

noncomputable def capacity (x : Node E) (z : ℂ × ℂ) : ℝ := Real.sqrt ((∏ i, (bin D x i z).card : ℕ) : ℝ)

lemma child_bin (x : Node E) (z : covered D x) (i : Fin 4) :
    (labels D (child D x z) i).card ≤ (bin D x i z).card := by
  classical
  have hsub : labels D (child D x z) i ⊆ (bin D x i z).image Subtype.val := by
    intro p hp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hp
    obtain ⟨a,ha,rfl⟩ := mem_map.mp he
    have ha' : (layout D x).center a=z := (mem_filter.mp ha).2
    exact mem_image.mpr ⟨atSlot D x i a, ha' ▸ bin_hit D x i a, rfl⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le)

noncomputable def children : Peel17.Children (family D) (fun x => covered D x) :=
  ⟨child D,fun x z => capacity D x z,fun x z => Real.sqrt_le_sqrt (by exact_mod_cast
      (Finset.prod_le_prod' (fun i (_ : i ∈ Finset.univ) => child_bin D x z i))), child_partition D⟩


/-- The exact pointwise conclusion of the local saturated-packing theorem:
it involves only normalized full-bin capacities and actual counts, no actual
child densities or asymptotic quantities. -/
def Fork (δ η : ℝ) : Prop := ∀ x : Node E, 2 ≤ x.marks.card → (δ/2)*vol D x ≤ x.marks.card →
  (∑ z : covered D x, capacity D x z) ≤ (1-η)*vol D x ∨
    ∃ z : covered D x, ∃ e : ℝ, 0 ≤ e ∧ e ≤ 1 ∧ capacity D x z ≤ (1-e/2)*vol D x ∧
      (1-e/4)*(x.marks.card:ℝ) ≤ (slice D x z).card

/-- Convert a raw unbounded root sequence into the input for terminal
extraction, with active rather than declared labels. -/
lemma grow_of_root {δ : ℝ} (hd : 0 ≤ δ) (grow : ∀ n : ℕ, ∃ r : R, n ≤ Fintype.card (E r) ∧
      δ*Real.sqrt ((∏ i, Fintype.card (P r i) : ℕ) : ℝ) ≤ Fintype.card (E r)) :
    ∀ n : ℕ, ∃ x : Node E, n ≤ x.marks.card ∧ δ ≤ Peel17.dens (family D) x := by
  classical
  intro n
  obtain ⟨r,hr,hdense⟩ := grow (n+1)
  have : Nonempty (E r) := Fintype.card_pos_iff.1 (by omega)
  let x : Node E := ⟨r,univ,univ_nonempty⟩
  have hv : vol D x ≤ Real.sqrt ((∏ i, Fintype.card (P r i) : ℕ) : ℝ) := by
    apply Real.sqrt_le_sqrt
    exact_mod_cast (Finset.prod_le_prod' (fun i (_:i∈Finset.univ) => (labels D x i).card_le_univ))
  refine ⟨x,by simpa [x] using (Nat.le_of_succ_le hr),?_⟩
  exact (le_div_iff₀ (vol_pos D x)).2 <| (mul_le_mul_of_nonneg_left hv hd).trans (by simpa [x, family] using hdense)

lemma terminal {δ η : ℝ} (hd : 0 < δ) (he : 0 < η) (h1 : η ≤ 1)
    (grow : ∀ n : ℕ, ∃ x : Node E, n ≤ x.marks.card ∧ δ ≤ Peel17.dens (family D) x) (h : Fork D δ η) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, ∃ x : Node E, n ≤ x.marks.card ∧
      (δ/2)*vol D x ≤ x.marks.card ∧ δ*η/2*vol D x ≤
        ∑ z : covered D x, if capacity D x z ≤ B then ((slice D x z).card:ℝ) else 0 := by
  classical
  have H := Peel17.terminal_extraction (family D) (children D) hd he h1 grow
  have split : ∀ x, 2 ≤ (family D).count x → δ/2 ≤ Peel17.dens (family D) x →
      (∑ z, (children D).cap x z) ≤ (1-η)*(family D).vol x ∨ ∃ y, Peel17.Dominates (family D) x y := by
    intro x big hx
    rcases h x big ((le_div_iff₀ (vol_pos D x)).1 hx) with gap | ⟨z,e,h0,h1,cap,rest⟩
    · exact Or.inl gap
    · exact Or.inr ⟨child D x z,child_smaller D x big z,e,h0,h1,((children D).vol_le x z).trans cap,
        by change _ ≤ ((child D x z).marks.card:ℝ); rwa [child_count]⟩
  obtain ⟨B,hB,hB'⟩ := H split
  refine ⟨B,hB,fun n => ?_⟩
  obtain ⟨x,hn,hx,hcut⟩ := hB' n
  refine ⟨x,hn,(le_div_iff₀ (vol_pos D x)).1 hx,?_⟩
  simpa only [children,family,child_count] using hcut

/-- The active parts of a dense node are balanced on its volume scale. -/
lemma part_bound (x : Node E) {d : ℝ} (hd : 0 ≤ d) (hx : d * vol D x ≤ x.marks.card) (i : Fin 4) :
    d^3*((labels D x i).card:ℝ)^2 ≤ vol D x := by
  let a (j : Fin 4) := ((labels D x j).card : ℝ)
  have pos (j : Fin 4) : 0 < a j := by dsimp [a]; exact_mod_cast part_pos D x j
  have norm : (vol D x)^2 = a 0*a 1*a 2*a 3 := by
    rw [vol, Real.sq_sqrt (Nat.cast_nonneg _), Fin.prod_univ_four]; dsimp [a]; push_cast; rfl
  have pair (i j : Fin 4) (hn : i ≠ j) : (x.marks.card:ℝ) ≤ a i*a j := by dsimp [a]; exact_mod_cast pair_count D x i j hn
  have A (i j k l : Fin 4) (N : (vol D x)^2 = a i*a j*a k*a l) (jk : j ≠ k) (kl : k ≠ l) (jl : j ≠ l) : d^3*(a i)^2 ≤ vol D x :=
    PeelGeom17.part_balance hd (Nat.cast_nonneg _) (vol_pos D x).le (pos i) (pos j) (pos k) (pos l)
      N hx (pair j k jk) (pair k l kl) (pair j l jl)
  fin_cases i
  · exact A 0 1 2 3 norm (by decide) (by decide) (by decide)
  · exact A 1 0 2 3 (by rw [norm]; ring) (by decide) (by decide) (by decide)
  · exact A 2 0 1 3 (by rw [norm]; ring) (by decide) (by decide) (by decide)
  · exact A 3 0 1 2 (by rw [norm]; ring) (by decide) (by decide) (by decide)

/-- The actual retained patch in a parent. Its row maps remain defined
on all original labels but need only be injective on the used ones. -/
structure Exact (x : Node E) extends Realization (Inc D x) where
  center_inj : Function.Injective center
  row_inj : ∀ i, Set.InjOn (fun q : P x.root i => (slope ⟨i,q⟩,offset ⟨i,q⟩)) (labels D x i)
  sector : ∀ p, slope p ∈ D.K x.root p
  exact_slope : ∀ p, D.fixed x.root p → slope p=D.target x.root p

/-- Restrict the chosen arrangement to sampled genuine events. -/
lemma exact_selected (x : Node E) (hx : 2 ≤ x.marks.card) (S : Finset x.marks) (hS : S.Nonempty)
    (hc : Set.InjOn (layout D x).center S)
    (hr : ∀ i, ∀ a ∈ S, ∀ b ∈ S, geom D x i (D.pt x.root i a) = geom D x i (D.pt x.root i b) →
      D.pt x.root i a = D.pt x.root i b) :
    ∃ y : Node E, y.marks.card=S.card ∧ (∀ i, (labels D y i).card ≤ (labels D x i).card) ∧ Nonempty (Exact D y) := by
  classical
  let emb := Function.Embedding.subtype (· ∈ x.marks)
  let y : Node E := ⟨x.root,S.map emb,hS.map⟩
  have subset : y.marks ⊆ x.marks := fun e he => by
    obtain ⟨f,_,rfl⟩ := mem_map.mp he
    exact f.property
  let back (e : y.marks) : x.marks := ⟨e,subset e.property⟩
  have active (e : y.marks) : back e ∈ S := by
    obtain ⟨f,hf,he⟩ := mem_map.mp e.property
    have he' : f=back e := Subtype.ext he
    simpa [←he'] using hf
  have bi : Function.Injective back := fun _ _ h => Subtype.ext (congrArg (Subtype.val : x.marks → E x.root) h)
  let L := layout D x
  let A : Realization (Inc D y) := ⟨L.center ∘ back,L.slope,L.offset,fun p e h => L.onRow p (back e) h⟩
  refine ⟨y,card_map _,fun i => card_le_card (image_subset_image subset),⟨⟨A,?_,?_,L.sector hx,L.exact_slope hx⟩⟩⟩
  · intro e f he; exact bi (hc (active e) (active f) he)
  · intro i a ha b hb h
    obtain ⟨e,he,rfl⟩ := mem_image.mp ha
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hb
    exact hr i _ (active ⟨e,he⟩) _ (active ⟨f,hf⟩) h


/-- Replicate the small-child mass as a finite set and sample literal
centers and site representatives. -/
lemma sample (x : Node E) {δ η B : ℝ} (cut : δ*η/2*vol D x ≤
    ∑ z : covered D x, if capacity D x z ≤ B then ((slice D x z).card:ℝ) else 0) :
    ∃ S : Finset x.marks, δ*η/2*vol D x ≤ (((⌈B^2⌉₊+1)^5:ℕ):ℝ)*S.card ∧
      Set.InjOn (layout D x).center S ∧
      ∀ i, ∀ a ∈ S, ∀ b ∈ S, geom D x i (D.pt x.root i a) = geom D x i (D.pt x.root i b) →
        D.pt x.root i a=D.pt x.root i b := by
  classical
  let c (e : x.marks) : covered D x := ⟨(layout D x).center e, mem_image_of_mem _ (mem_univ e)⟩
  let A := univ.filter (fun e => capacity D x (c e) ≤ B)
  have hs (z : covered D x) : Fintype.card {a // c a=z} = (slice D x z).card := by
    rw [Fintype.card_subtype]; unfold slice; congr 1
    ext e; simp [c, Subtype.ext_iff]
  have hc := PeelGeom17.small_card c (fun z => capacity D x z) B
  have hc' : A.card = ∑ z : covered D x, if capacity D x z ≤ B then (slice D x z).card else 0 := by
    simpa only [hs] using hc
  have hA : δ*η/2*vol D x ≤ A.card := cut.trans_eq (by rw [hc']; push_cast; rfl)
  have inj : Function.Injective (fun e i => atSlot D x i e) := by
    intro e f he; apply Subtype.ext; apply D.pair x.root 0 1 (by decide)
    exact Prod.ext (congrArg Subtype.val (congrFun he 0)) (congrArg Subtype.val (congrFun he 1))
  obtain ⟨S,_,hn,H,T⟩ := PeelGeom17.bounded_children (fun i => labels D x i) (fun _ => ℂ × ℂ)
    (atSlot D x) c (fun i a => geom D x i a) (fun i z => bin D x i z)
    (bin_hit D x) (bin_fiber D x) inj A B (fun e he => (mem_filter.mp he).2)
  refine ⟨S,hA.trans ?_,fun _ hx _ hy eq => H hx hy (Subtype.ext eq),?_⟩
  · exact_mod_cast (show A.card ≤ (⌈B^2⌉₊+1)^5*S.card by simpa using hn)
  · intro i a ha b hb eq
    exact congrArg Subtype.val (T i a ha b hb eq)

/-- Composite hereditary reduction: if the finite secondary web family
has unbounded positive density, a fixed local capacity fork suffices to
produce unbounded truly realized subwebs with a bona fide exact secondary
coordinatization, at positive density against each squared part size.
The marked events and primary labels themselves are not redefined. -/
theorem exact_patches {δ η : ℝ} (hd : 0 < δ) (he : 0 < η) (h1 : η ≤ 1)
    (grow : ∀ n : ℕ, ∃ x : Node E, n ≤ x.marks.card ∧ δ ≤ Peel17.dens (family D) x)
    (fork : Fork D δ η) : ∃ κ : ℝ, 0 < κ ∧ ∀ n : ℕ, ∃ x : Node E, n ≤ x.marks.card ∧
       Nonempty (Exact D x) ∧ ∀ i, κ*((labels D x i).card:ℝ)^2 ≤ x.marks.card := by
  classical
  obtain ⟨B,_,H⟩ := terminal D hd he h1 grow fork
  let k : ℕ := (⌈B^2⌉₊+1)^5
  have hk : 0 < (k:ℝ) := Nat.cast_pos.2 (pow_pos (Nat.succ_pos _) _)
  let γ := δ*η/2/(k:ℝ)
  have hγ : 0 < γ := div_pos (div_pos (mul_pos hd he) (by norm_num)) hk
  let κ := γ*(δ/2)^3
  have hκ : 0 < κ := mul_pos hγ (pow_pos (by positivity) _)
  refine ⟨κ,hκ,fun n => ?_⟩
  obtain ⟨m,hm⟩ := exists_nat_ge ((n+1:ℝ)/γ+2)
  obtain ⟨x,hx0,hx,hcut⟩ := H m
  have cnt : (n+1:ℝ)/γ+2 ≤ x.marks.card := hm.trans (by exact_mod_cast hx0)
  have nn : 0 ≤ (n+1:ℝ)/γ := div_nonneg (by positivity) hγ.le
  have two : 2 ≤ x.marks.card := by exact_mod_cast (show (2:ℝ) ≤ x.marks.card by linarith)
  obtain ⟨S,hS,hc,hr⟩ := sample D x hcut
  have density : γ * vol D x ≤ S.card := by
    unfold γ; rw [div_mul_eq_mul_div,div_le_iff₀ hk]; simpa [k, mul_comm] using hS
  have size : (n+1:ℝ) ≤ S.card := by
    have t : (n+1:ℝ)/γ ≤ x.marks.card := by linarith
    simpa [mul_comm] using ((div_le_iff₀ hγ).mp t).trans ((mul_le_mul_of_nonneg_right (count_le D x) hγ.le).trans (by simpa [mul_comm] using density))
  have sz : n+1 ≤ S.card := by exact_mod_cast size
  obtain ⟨y,hc',hy,exactY⟩ := exact_selected D x two S (card_pos.1 (by omega)) hc hr
  refine ⟨y,by omega,exactY,fun i => ?_⟩
  rw [hc']
  calc κ*((labels D y i).card:ℝ)^2 ≤ κ*((labels D x i).card:ℝ)^2 := by
         apply mul_le_mul_of_nonneg_left _ hκ.le
         exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hy i) _
       _ = γ*((δ/2)^3*((labels D x i).card:ℝ)^2) := by dsimp [κ]; ring
       _ ≤ γ*vol D x := mul_le_mul_of_nonneg_left (part_bound D x (by linarith) hx i) hγ.le
       _ ≤ _ := density

end Erdos101.WebPeel17
