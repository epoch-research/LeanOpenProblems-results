import Submission.PortDef

/-!
# Finite planting of a port layout

All four sorts of labels are embedded in one ambient type. A new group is
planted outside the image of the previously assigned labels, including the
fixed evens. In the local lemma witnesses are deferred to a finite Hall
matching; in the global lemma they are reserved as part of each group.
-/

namespace E713.Ports

open Finset
open scoped Classical

/-- Pack disjoint blocks around an already embedded base. The forbidden set is
always the image of a subset of the *original* label type `B`. The local
predicate `Q` can be arbitrary: on each block the output agrees with the whole
local assignment chosen for that block. -/
private theorem pack_blocks {B I V : Type*} [Fintype B] [DecidableEq B] (s : Finset I)
    (base : Finset B) (seed : B → V) (hseed : Set.InjOn seed base)
    (D : I → Finset B) (hb : ∀ i, Disjoint base (D i))
    (hd : Pairwise fun i j => Disjoint (D i) (D j)) (Q : I → (B → V) → Prop)
    (hstep : ∀ i (F : Finset V), F.card ≤ Fintype.card B →
      ∃ g : B → V, Q i g ∧ Set.InjOn g (D i) ∧ ∀ b ∈ D i, g b ∉ F) :
    ∃ f : B → V, Set.InjOn f ↑(base ∪ s.biUnion D) ∧ Set.EqOn f seed base ∧
      ∀ i ∈ s, ∃ g, Q i g ∧ Set.EqOn f g (D i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨seed, by simpa using hseed, fun _ _ => rfl, by simp⟩
  | @insert i s his ih =>
    obtain ⟨f, hf, hbase, hprev⟩ := ih
    let old := base ∪ s.biUnion D
    obtain ⟨g, hg, hginj, hfresh⟩ := hstep i (old.image f)
      (card_image_le.trans old.card_le_univ)
    have hdis : Disjoint old (D i) :=
      disjoint_union_left.mpr ⟨hb i, (disjoint_biUnion_left ..).mpr
        (fun j hj => hd (fun hji => his (hji ▸ hj)))⟩
    let out (b : B) : V := if b ∈ D i then g b else f b
    have hold : Set.EqOn out f old := fun b h => if_neg (disjoint_left.mp hdis h)
    have hnew : Set.EqOn out g (D i) := fun b h => if_pos h
    have hdom : base ∪ (insert i s).biUnion D = old ∪ D i := by
      rw [biUnion_insert]; dsimp [old]; ac_rfl
    refine ⟨out, ?_, ?_, ?_⟩
    · rw [hdom, coe_union, Set.injOn_union (disjoint_coe.mpr hdis)]
      refine ⟨hf.congr hold.symm, hginj.congr hnew.symm, ?_⟩
      intro b hu c hv heq
      rw [hold hu, hnew hv] at heq
      exact hfresh c hv (heq ▸ mem_image_of_mem f hu)
    · exact fun b h => (hold (mem_union_left _ h)).trans (hbase h)
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact ⟨g, hg, hnew⟩
      obtain ⟨g', hg', he⟩ := hprev j hj
      exact ⟨g', hg', fun b h => (hold (mem_union_right _
        (subset_biUnion_of_mem D hj h))).trans (he h)⟩

variable {Y X A E V : Type*}

/-- A `none` key denotes an even label, or a deferred witness. -/
private def blockKey (T : Layout Y X A E) {k : ℕ} (reserve : Bool) :
    Label Y X A E k → Option A
  | .even _ => none
  | .odd x => some (T.group x)
  | .line a => some a
  | .wit e _ => if reserve then some (T.group (T.odd e)) else none

private def active {k : ℕ} (reserve : Bool) : Label Y X A E k → Prop
  | .wit _ _ => reserve = true
  | _ => True

/-- Incidences to be realized in a single block. -/
private def SoundAt [Fintype V] (T : Layout Y X A E) (k : ℕ) (R : V → V → Prop)
    (y : Y ↪ V) (P : Finset V) (reserve : Bool) (a : A) (f : Label Y X A E k → V) : Prop :=
  (∀ x, T.group x = a → f (.odd x) ∈ P ∧ R (f (.odd x)) (f (.line a))) ∧
  (reserve = true → ∀ e, T.group (T.odd e) = a → ∀ j,
    f (.wit e j) ∈ joint R (f (.odd (T.odd e))) (y (T.even e)))

private structure Stars [Fintype V] (T : Layout Y X A E) (k : ℕ) (R : V → V → Prop)
    (y : Y ↪ V) (P : Finset V) (reserve : Bool) where
  val : Label Y X A E k → V
  inj : Set.InjOn val {b | active reserve b}
  even_eq : ∀ i, val (.even i) = y i
  odd_mem : ∀ x, val (.odd x) ∈ P
  line_inc : ∀ x, R (val (.odd x)) (val (.line (T.group x)))
  wit_mem : reserve = true → ∀ e j,
    val (.wit e j) ∈ joint R (val (.odd (T.odd e))) (y (T.even e))

variable [Fintype Y] [Fintype X] [Fintype A] [Fintype E] [Fintype V]

/-- Specialize block packing to the groups of the layout. `v` is only an
arbitrary value for the total seed function outside the even labels. -/
private theorem plant_stars (T : Layout Y X A E) (k : ℕ) (R : V → V → Prop)
    (y : Y ↪ V) (P : Finset V) (reserve : Bool) (v : V)
    (hplant : ∀ a (F : Finset V), F.card ≤ Fintype.card (Label Y X A E k) →
      ∃ g : Label Y X A E k → V, SoundAt T k R y P reserve a g ∧
        Set.InjOn g {b | blockKey T reserve b = some a} ∧
        ∀ b, blockKey T reserve b = some a → g b ∉ F) :
    Nonempty (Stars T k R y P reserve) := by
  let base := (univ : Finset Y).image (Label.even (X := X) (A := A) (E := E) (k := k))
  let seed : Label Y X A E k → V
    | .even i => y i
    | _ => v
  let D (a : A) := (univ : Finset (Label Y X A E k)).filter (blockKey T reserve · = some a)
  have hm {a : A} {b : Label Y X A E k} : b ∈ D a ↔ blockKey T reserve b = some a :=
    mem_filter_univ b
  have hseed : Set.InjOn seed base := by
    intro b hb c hc heq
    obtain ⟨i, _, rfl⟩ := mem_image.mp hb
    obtain ⟨j, _, rfl⟩ := mem_image.mp hc
    exact congrArg Label.even (y.injective heq)
  have hbase (a : A) : Disjoint base (D a) := by
    apply disjoint_left.mpr
    rintro b hb h
    obtain ⟨i, _, rfl⟩ := mem_image.mp hb
    simpa [blockKey] using (hm.mp h)
  have hpair : Pairwise (fun i j => Disjoint (D i) (D j)) :=
    fun _ _ hij => disjoint_left.mpr fun _ hu hv =>
      hij (Option.some.inj ((hm.mp hu).symm.trans (hm.mp hv)))
  obtain ⟨f, hfinj, hfe, hblock⟩ := pack_blocks univ base seed hseed D hbase hpair
    (SoundAt T k R y P reserve) (by
      intro a F hF
      obtain ⟨g, hg, hi, hf⟩ := hplant a F hF
      exact ⟨g, hg, fun _ hb _ hc h => hi (hm.mp hb) (hm.mp hc) h,
        fun b hb => hf b (hm.mp hb)⟩)
  have hdom : base ∪ univ.biUnion D = univ.filter (active reserve) := by
    ext b
    cases b <;> cases reserve <;> simp [base, D, blockKey, active]
  rw [hdom] at hfinj
  have hodd (x : X) : f (.odd x) ∈ P ∧ R (f (.odd x)) (f (.line (T.group x))) := by
    obtain ⟨g, hg, hfg⟩ := hblock (T.group x) (mem_univ _)
    rw [hfg ((hm (b := .odd x)).mpr rfl), hfg ((hm (b := .line (T.group x))).mpr rfl)]
    exact hg.1 x rfl
  refine ⟨⟨f, ?_, fun i => hfe (mem_image_of_mem _ (mem_univ i)),
    fun x => (hodd x).1, fun x => (hodd x).2, ?_⟩⟩
  · exact fun _ hb _ hc h => hfinj ((mem_filter_univ _).mpr hb) ((mem_filter_univ _).mpr hc) h
  · intro hr e j
    obtain ⟨g, hg, hfg⟩ := hblock (T.group (T.odd e)) (mem_univ _)
    rw [hfg ((hm (b := .wit e j)).mpr (by simp [blockKey, hr])),
      hfg ((hm (b := .odd (T.odd e))).mpr rfl)]
    exact hg.2 hr e rfl j

omit [Fintype Y] [Fintype X] [Fintype A] [Fintype E] in
/-- Package a line, its distinct odd labels and (optionally) its link
witnesses as one block for `plant_stars`. No separation between the ambient
point and line types is used. -/
private theorem make_block (T : Layout Y X A E) (k : ℕ) (R : V → V → Prop)
    (y : Y ↪ V) (P : Finset V) (reserve : Bool) (a : A) (F : Finset V)
    (l : V) (o : X ↪ V) (w : E → Fin k → V) (hl : l ∉ F)
    (ho : ∀ x, o x ∈ P ∧ o x ∉ F ∧ o x ≠ l ∧ R (o x) l)
    (hw : reserve = true → ∀ e j, w e j ∈ joint R (o (T.odd e)) (y (T.even e)) ∧
      w e j ∉ F ∧ w e j ≠ l ∧ ∀ x, w e j ≠ o x)
    (hd : reserve = true → ∀ e e', T.group (T.odd e) = a → T.group (T.odd e') = a →
      ∀ j j', w e j = w e' j' → e = e' ∧ j = j') :
    ∃ g : Label Y X A E k → V, SoundAt T k R y P reserve a g ∧
      Set.InjOn g {b | blockKey T reserve b = some a} ∧
      ∀ b, blockKey T reserve b = some a → g b ∉ F := by
  let g : Label Y X A E k → V
    | .odd x => o x
    | .wit e j => w e j
    | _ => l
  refine ⟨g, ⟨fun x _ => ⟨(ho x).1, (ho x).2.2.2⟩, fun hr e _ j => (hw hr e j).1⟩, ?_, ?_⟩
  · rintro b hb c hc h
    change blockKey T reserve b = some a at hb
    change blockKey T reserve c = some a at hc
    have key {e : E} {j : Fin k} (he : blockKey T reserve (.wit e j) = some a) :
        reserve = true ∧ T.group (T.odd e) = a := by
      cases reserve with
      | false => cases he
      | true => exact ⟨rfl, Option.some.inj he⟩
    cases b with
    | even _ => cases hb
    | odd x =>
      cases c with
      | even _ => cases hc
      | odd x' => exact congrArg Label.odd (o.injective h)
      | line _ => exact ((ho x).2.2.1 h).elim
      | wit e j => exact ((hw (key hc).1 e j).2.2.2 x h.symm).elim
    | line b =>
      cases c with
      | even _ => cases hc
      | odd x => exact ((ho x).2.2.1 h.symm).elim
      | line c => exact congrArg Label.line ((Option.some.inj hb).trans (Option.some.inj hc).symm)
      | wit e j => exact ((hw (key hc).1 e j).2.2.1 h.symm).elim
    | wit e j =>
      obtain ⟨hr, he⟩ := key hb
      cases c with
      | even _ => cases hc
      | odd x => exact ((hw hr e j).2.2.2 x h).elim
      | line _ => exact ((hw hr e j).2.2.1 h).elim
      | wit e' j' =>
        obtain ⟨rfl, rfl⟩ := hd hr e e' he (key hc).2 j j' h
        rfl
  · intro b hb
    cases b with
    | even _ => cases hb
    | odd x => exact (ho x).2.1
    | line _ => exact hl
    | wit e j =>
      cases reserve with
      | false => cases hb
      | true => exact (hw rfl e j).2.1

omit [Fintype Y] [Fintype X] [Fintype A] [Fintype E] in
/-- Read a placement from completed witnesses and the already planted stars. -/
private theorem finish_stars {T : Layout Y X A E} {k : ℕ} {R : V → V → Prop}
    {y : Y ↪ V} {P : Finset V} {reserve : Bool} (s : Stars T k R y P reserve)
    (g : Label Y X A E k ↪ V) (hbase : ∀ b, active false b → g b = s.val b)
    (hw : ∀ e j, g (.wit e j) ∈ joint R (s.val (.odd (T.odd e))) (y (T.even e))) :
    ∃ p : Placement T k R, (∀ i, p.label (.even i) = y i) ∧ (∀ x, p.label (.odd x) ∈ P) := by
  have he i := (hbase (.even i) trivial).trans (s.even_eq i)
  refine ⟨⟨g, ?_, ?_, ?_⟩, he, ?_⟩
  · intro x
    rw [hbase (.odd x) trivial, hbase (.line _) trivial]
    exact s.line_inc x
  · intro e j
    rw [he]
    exact (mem_joint.mp (hw e j)).2
  · intro e j
    rw [hbase (.odd _) trivial]
    exact (mem_joint.mp (hw e j)).1
  · intro x
    change g (.odd x) ∈ P
    rw [hbase (.odd x) trivial]
    exact s.odd_mem x

/-- Hall completion around a prescribed partial injection. A tested subset is
already injected on the prescribed part, or it contains a whole large pool in
its union of eligible values. -/
private theorem complete_large_pools {B V : Type*} [Fintype B] (s : Finset B) (f : B → V)
    (hf : Set.InjOn f s) (pool : B → Finset V)
    (hbig : ∀ b ∉ s, Fintype.card B ≤ (pool b).card) :
    ∃ g : B ↪ V, (∀ b ∈ s, g b = f b) ∧ ∀ b ∉ s, g b ∈ pool b := by
  let elig (b : B) : Finset V := if b ∈ s then {f b} else pool b
  have hall (d : Finset B) : d.card ≤ (d.biUnion elig).card := by
    by_cases h : d ⊆ s
    · have hd : Set.InjOn f d := hf.mono h
      rw [← card_image_of_injOn hd]
      apply card_le_card
      rintro _ hz
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hz
      exact mem_biUnion.mpr ⟨b, hb, by simp [elig, h hb]⟩
    · obtain ⟨b, hb, hbs⟩ := not_subset.mp h
      apply d.card_le_univ.trans ((hbig b hbs).trans (card_le_card ?_))
      simpa only [elig, if_neg hbs] using subset_biUnion_of_mem elig hb
  obtain ⟨g, hi, hsel⟩ := (all_card_le_biUnion_card_iff_existsInjective' elig).mp hall
  exact ⟨⟨g, hi⟩, fun b hb => by simpa [elig, hb] using hsel b,
    fun b hb => by simpa [elig, hb] using hsel b⟩

/-- Local large-pool assembler. First plant all old lines and their odd port
labels. Then each unplaced witness has a pool of at least the total number of
labels, so even arbitrary overlaps of these pools cause no obstruction. -/
theorem exists_placement_local (T : Layout Y X A E) (k : ℕ) (R : V → V → Prop)
    (y : Y ↪ V) (P : Finset V)
    (hcommon : ∀ x ∈ P, ∀ e : E, Fintype.card (Label Y X A E k) ≤
      (joint R x (y (T.even e))).card)
    (hstar : ∀ F : Finset V, F.card ≤ Fintype.card (Label Y X A E k) →
      ∃ l ∉ F, Fintype.card X ≤ (P.filter (fun x => x ∉ F ∧ x ≠ l ∧ R x l)).card) :
    ∃ p : Placement T k R, (∀ i, p.label (.even i) = y i) ∧ (∀ x, p.label (.odd x) ∈ P) := by
  obtain ⟨v, _, _⟩ := hstar ∅ (by simp)
  obtain ⟨s⟩ := plant_stars T k R y P false v (by
    intro a F hF
    obtain ⟨l, hl, hcard⟩ := hstar F hF
    obtain ⟨o, ho⟩ := Function.Embedding.exists_of_card_le_finset hcard
    exact make_block T k R y P false a F l o (fun _ _ => l) hl
      (fun x => mem_filter.mp (ho ⟨x, rfl⟩)) (by simp) (by simp))
  let D := (univ : Finset (Label Y X A E k)).filter (active false)
  let pool : Label Y X A E k → Finset V
    | .wit e _ => joint R (s.val (.odd (T.odd e))) (y (T.even e))
    | _ => ∅
  obtain ⟨g, hg, hw⟩ := complete_large_pools D s.val
    (fun _ hb _ hc h => s.inj ((mem_filter_univ _).mp hb) ((mem_filter_univ _).mp hc) h) pool (by
      intro b hb
      cases b <;> simp [D, active] at hb
      exact hcommon _ (s.odd_mem _) _)
  exact finish_stars s g (fun b hb => hg b ((mem_filter_univ _).mpr hb))
    (fun e j => hw (.wit e j) (by simp [D, active]))

/-- Global separated-pool assembler. Each new odd point avoids incidence to
all previously used values, so its entire witness pool is fresh. Within this
group, distinct links test distinct even centers by `Layout.separated`. -/
theorem exists_placement_global (T : Layout Y X A E) (k : ℕ) (R : V → V → Prop)
    (y : Y ↪ V) (P : Finset V)
    (hcommon : ∀ x ∈ P, ∀ i : Y, k ≤ (joint R x (y i)).card)
    (hdisj : ∀ x ∈ P, ∀ x' ∈ P, ∀ i j : Y, i ≠ j →
      Disjoint (joint R x (y i)) (joint R x' (y j)))
    (hpoints : ∀ x ∈ P, ∀ i : Y, Disjoint P (joint R x (y i)))
    (hstar : ∀ F : Finset V, F.card ≤ Fintype.card (Label Y X A E k) →
      ∃ l ∉ F, (∀ i, ¬ R (y i) l) ∧ Fintype.card X ≤
        (P.filter (fun x => x ∉ F ∧ x ≠ l ∧ R x l ∧ ∀ z ∈ F, ¬ R x z)).card) :
    ∃ p : Placement T k R, (∀ i, p.label (.even i) = y i) ∧ (∀ x, p.label (.odd x) ∈ P) := by
  obtain ⟨v, _, _⟩ := hstar ∅ (by simp)
  obtain ⟨s⟩ := plant_stars T k R y P true v (by
    intro a F hF
    obtain ⟨l, hl, hline, hcard⟩ := hstar F hF
    obtain ⟨o, ho'⟩ := Function.Embedding.exists_of_card_le_finset hcard
    have ho x := mem_filter.mp (ho' ⟨x, rfl⟩)
    let pool (e : E) := joint R (o (T.odd e)) (y (T.even e))
    have hchoose (e : E) : ∃ w : Fin k ↪ V, ∀ j, w j ∈ pool e := by
      obtain ⟨w, hw⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin k) (s := pool e)
        (by simpa [pool] using hcommon _ (ho (T.odd e)).1 (T.even e))
      exact ⟨w, fun j => hw ⟨j, rfl⟩⟩
    choose w hw using hchoose
    refine make_block T k R y P true a F l o (fun e j => w e j) hl
      (fun x => ⟨(ho x).1, (ho x).2.1, (ho x).2.2.1, (ho x).2.2.2.1⟩) ?_ ?_
    · intro _ e j
      have hj := hw e j
      have hinc := mem_joint.mp hj
      refine ⟨hj, fun hz => (ho (T.odd e)).2.2.2.2 _ hz hinc.1,
        fun heq => hline (T.even e) (heq ▸ hinc.2), ?_⟩
      exact fun x heq => disjoint_left.mp (hpoints _ (ho (T.odd e)).1 (T.even e))
        (ho x).1 (heq ▸ hj)
    · intro _ e e' he he' j j' hww
      have heq : e = e' := by
        apply T.separated _ _ (he.trans he'.symm)
        by_contra hne
        exact disjoint_left.mp (hdisj _ (ho (T.odd e)).1 _ (ho (T.odd e')).1 _ _ hne)
          (hw e j) (hww.symm ▸ hw e' j')
      subst e'
      exact ⟨rfl, (w e).injective hww⟩)
  have hi : Function.Injective s.val := by
    intro b c h
    exact s.inj (show active true b by cases b <;> trivial)
      (show active true c by cases c <;> trivial) h
  exact finish_stars s ⟨s.val, hi⟩ (fun _ _ => rfl) (s.wit_mem rfl)

#print axioms exists_placement_local
#print axioms exists_placement_global

end E713.Ports
