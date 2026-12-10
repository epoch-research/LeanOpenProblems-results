import Submission.SkipDefs

/-! The seed configurations and their dead subset, counted using ordered host words. -/

namespace SkipTree

variable {V W : Type*}

/-- The common number of orders of all host vertices except a specified one. -/
def C (W : Type*) [Fintype W] : ℕ := (Fintype.card W - 1).factorial

theorem C_pos (W : Type*) [Fintype W] : 0 < C W := Nat.factorial_pos _

section Orders

variable [Fintype W]

/-- A word containing every host vertex except `v`, exactly once. -/
abbrev OrderExcept (v : W) := {l : List W // (↑(v :: l) : Multiset W) = Finset.univ.val}

private noncomputable def orderWords (v : W) : Finset (List W) := by
  classical exact ((Finset.univ.erase v).toList.permutations).toFinset

private theorem mem_orderWords (v : W) (l : List W) :
    l ∈ orderWords v ↔ (↑(v :: l) : Multiset W) = Finset.univ.val := by
  classical
  rw [orderWords, List.mem_toFinset, List.mem_permutations, ← Multiset.coe_eq_coe,
    Finset.coe_toList, Finset.erase_val]
  have h := Multiset.cons_erase (s := (Finset.univ : Finset W).val) (a := v) (Finset.mem_univ v)
  constructor
  · intro hl
    change v ::ₘ (↑l : Multiset W) = _
    rw [hl, h]
  · intro hl
    exact (Multiset.cons_inj_right v).mp (hl.trans h.symm)

noncomputable instance (v : W) : Fintype (OrderExcept v) :=
  Fintype.subtype (orderWords v) (mem_orderWords v)

theorem card_orderExcept (v : W) : Nat.card (OrderExcept v) = C W := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype (orderWords v) (mem_orderWords v),
    orderWords, List.toFinset_card_of_nodup (List.nodup_permutations _ (Finset.nodup_toList _)),
    List.length_permutations, Finset.length_toList, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, C]

end Orders

section Seed

variable [Fintype V] [Fintype W] [DecidableEq V] [Inhabited W]
variable {x y : V} {G : SimpleGraph W}

private theorem seed_slots (c : Cfg (Plan.seed x y) G) (v : V) : c.slots v = [] := by
  apply List.eq_nil_iff_length_eq_zero.mpr
  simpa using c.size_slots v

private def seedDart (c : Cfg (Plan.seed x y) G) : G.Dart :=
  ⟨(c.f x, c.f y), c.map_edge x y (by simp)⟩

omit [Fintype W] [Inhabited W] in
private theorem seed_word_bag (u v : W) (F T : List W) :
    (↑(v :: (F ++ u :: T)) : Multiset W) = (↑[u, v] : Multiset W) + ↑F + ↑T := by
  change (↑[v] : Multiset W) + (↑F + (↑[u] + ↑T)) = (↑[u] + ↑[v]) + ↑F + ↑T
  ac_rfl

/-- Put the image of `x` between the two words. Its position records the cut. -/
private def seedOrder (c : Cfg (Plan.seed x y) G) : OrderExcept (c.f y) := by
  refine ⟨c.free ++ c.f x :: c.waste, (seed_word_bag _ _ _ _).trans ?_⟩
  simpa [seed_slots] using c.bag

private abbrev SeedCode (G : SimpleGraph W) := Σ d : G.Dart, OrderExcept d.snd

private def seedCode (c : Cfg (Plan.seed x y) G) : SeedCode G :=
  ⟨seedDart c, seedOrder c⟩

private theorem seed_ext {c b : Cfg (Plan.seed x y) G} (hx : c.f x = b.f x)
    (hy : c.f y = b.f y) (hF : c.free = b.free) (hT : c.waste = b.waste) : c = b := by
  refine Cfg.ext ?_ ?_ hF hT
  · funext v
    by_cases h₁ : v = x
    · exact h₁ ▸ hx
    by_cases h₂ : v = y
    · exact h₂ ▸ hy
    have h : v ∉ (Plan.seed x y).roles := by simp [h₁, h₂]
    rw [c.outside v h, b.outside v h]
  · funext v
    rw [seed_slots, seed_slots]

private theorem seed_avoids (c : Cfg (Plan.seed x y) G) :
    c.f x ∉ c.free ∧ c.f x ∉ c.waste := by
  have hn : (c.f y :: (c.free ++ c.f x :: c.waste)).Nodup := by
    apply Multiset.coe_nodup.mp
    change (↑(c.f y :: (seedOrder c).1) : Multiset W).Nodup
    rw [(seedOrder c).property]
    exact Finset.univ.nodup
  have hm := List.nodup_middle.mp (List.nodup_cons.mp hn).2
  simpa only [List.mem_append, not_or] using (List.nodup_cons.mp hm).1

private theorem seedCode_injective : Function.Injective (seedCode (x := x) (y := y) (G := G)) := by
  intro c b h
  have hx : c.f x = b.f x := congrArg (fun s : SeedCode G => s.1.fst) h
  have hy : c.f y = b.f y := congrArg (fun s : SeedCode G => s.1.snd) h
  have hword : c.free ++ c.f x :: c.waste = b.free ++ b.f x :: b.waste :=
    congrArg (fun s : SeedCode G => s.2.1) h
  obtain ⟨hneF, hneT⟩ := seed_avoids c
  rw [hx] at hneF hneT
  obtain ⟨hF, _, hT⟩ := (List.append_cons_inj_of_notMem hneF hneT).mp hword
  exact seed_ext hx hy hF hT

/-- Every seed configuration is encoded by a dart and one of finitely many words. -/
instance finite_seed (G : SimpleGraph W) (x y : V) : Finite (Cfg (Plan.seed x y) G) := by
  classical exact Finite.of_injective _ seedCode_injective

omit [Inhabited W] in
private theorem seedCode_ext {s t : SeedCode G} (hd : s.1 = t.1) (hl : s.2.1 = t.2.1) : s = t := by
  rcases s with ⟨s, a⟩
  rcases t with ⟨t, b⟩
  change s = t at hd
  subst t
  exact congrArg (Sigma.mk s) (Subtype.ext hl)

/-- Conversely, every order missing the dart's second vertex splits at its first vertex. -/
private theorem seedCode_surjective (hxy : x ≠ y) :
    Function.Surjective (seedCode (x := x) (y := y) (G := G)) := by
  rintro ⟨⟨⟨u,v⟩,huv⟩, ⟨l,hl⟩⟩
  change (↑(v :: l) : Multiset W) = Finset.univ.val at hl
  have hmem : u ∈ v :: l := by
    apply Multiset.mem_coe.mp
    rw [hl]
    exact Finset.mem_univ _
  obtain ⟨F, T, rfl⟩ := List.mem_iff_append.mp ((List.mem_cons.mp hmem).resolve_left huv.ne)
  let f (a : V) : W := if a = x then u else if a = y then v else default
  have hfx : f x = u := by simp [f]
  have hfy : f y = v := by simp [f, hxy.symm]
  let c : Cfg (Plan.seed x y) G := {
    f := f, slots := fun _ => [], free := F, waste := T
    outside := by
      intro a ha
      simp only [Plan.seed_roles, List.mem_cons, not_or] at ha
      simp [f, ha.1, ha.2]
    map_edge := by
      intro a b he
      obtain ⟨rfl,rfl⟩ : a = x ∧ b = y := by simpa using he
      simpa only [hfx, hfy] using huv
    size_slots := by simp
    skips := by simp
    bag := by
      simpa [hfx, hfy] using (seed_word_bag u v F T).symm.trans hl }
  refine ⟨c, seedCode_ext ?_ ?_⟩
  · exact SimpleGraph.Dart.ext _ _ (Prod.ext hfx hfy)
  · change F ++ f x :: T = F ++ u :: T
    rw [hfx]

/-- There are exactly `2m` choices of dart and `C W` orders for each dart. -/
theorem card_seed_eq (G : SimpleGraph W) {x y : V} (hxy : x ≠ y) :
    Nat.card (Cfg (Plan.seed x y) G) = 2 * G.edgeSet.ncard * C W := by
  classical
  rw [Nat.card_eq_of_bijective _ ⟨seedCode_injective, seedCode_surjective hxy⟩,
    Nat.card_sigma]
  simp only [card_orderExcept, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [G.dart_card_eq_twice_card_edges, ← Set.ncard_coe_finset G.edgeFinset, G.coe_edgeFinset]
  simp

/-- Lower-bound form for use in the tree-growth induction. -/
theorem card_seed_lower (G : SimpleGraph W) {x y : V} (hxy : x ≠ y) :
    2 * G.edgeSet.ncard * C W ≤ Nat.card (Cfg (Plan.seed x y) G) :=
  (card_seed_eq G hxy).ge

private abbrev DeadCode (W : Type*) [Fintype W] := Σ v : W, OrderExcept v

/-- For a dead configuration it suffices to remember the second endpoint and the order. -/
private def deadCode (c : {c : Cfg (Plan.seed x y) G // ¬ Live y c}) : DeadCode W :=
  ⟨c.1.f y, seedOrder c.1⟩

private noncomputable def firstNeighbor (G : SimpleGraph W) (s : DeadCode W) : Option W := by
  classical exact s.2.1.find? (fun w => decide (G.Adj s.1 w))

private theorem firstNeighbor_dead (c : {c : Cfg (Plan.seed x y) G // ¬ Live y c}) :
    firstNeighbor G (deadCode c) = some (c.1.f x) := by
  classical
  change (seedOrder c.1).1.find? (fun w => decide (G.Adj (c.1.f y) w)) = some (c.1.f x)
  apply List.find?_eq_some_iff_append.mpr
  refine ⟨?_, c.1.free, c.1.waste, rfl, ?_⟩
  · exact decide_eq_true (show G.Adj (c.1.f y) (c.1.f x) from (seedDart c.1).adj.symm)
  · intro a ha
    have hn : ¬G.Adj (c.1.f y) a := fun h => c.2 ⟨a, ha, h⟩
    simp [hn]

private theorem deadCode_injective : Function.Injective (deadCode (x := x) (y := y) (G := G)) := by
  intro c b h
  have hx : c.1.f x = b.1.f x := Option.some.inj (by
    simpa only [firstNeighbor_dead] using congrArg (firstNeighbor G) h)
  have hy : c.1.f y = b.1.f y := congrArg Sigma.fst h
  apply Subtype.ext
  apply seedCode_injective
  refine seedCode_ext (SimpleGraph.Dart.ext _ _ (Prod.ext hx hy)) ?_
  exact congrArg (fun s : DeadCode W => s.2.1) h

/-- Dead seed configurations inject into the vertex-indexed family of orders. -/
theorem card_seed_dead_le (G : SimpleGraph W) (x y : V) :
    Nat.card {c : Cfg (Plan.seed x y) G // ¬ Live y c} ≤ Fintype.card W * C W := by
  calc
    _ ≤ Nat.card (DeadCode W) := Nat.card_le_card_of_injective _ deadCode_injective
    _ = _ := by rw [Nat.card_sigma]; simp only [card_orderExcept]; simp

end Seed

end SkipTree
