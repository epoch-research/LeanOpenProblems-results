import Submission.PortBase

/-!
# Gluing a port grid

All labels are in the common model of `Join`. A row prescribes the extra core
pins (the ports), not the private core vertices. We replace each row by a fresh
placement with the same pins before gluing it to its chosen arm layers.
-/

namespace Erdos571.Port

open Finset SimpleGraph Function

variable {X V : Type*} {T : SimpleGraph X} {G : SimpleGraph V}
  {s : X → Bool} {c : V → Bool} {P B K : Part X} {a t M A : ℕ}

/-- The union of the images of a finite family of placements, including all pins. -/
noncomputable def placementUnion (f : Fin t → Placement T P G s c) : Finset V := by
  classical
  exact univ.image fun z : Fin t × P.verts ↦ (f z.1).val z.2

@[simp] theorem mem_placementUnion (f : Fin t → Placement T P G s c) (v : V) :
    v ∈ placementUnion f ↔ ∃ j x, (f j).val x = v := by
  classical
  simp [placementUnion]

theorem card_placementUnion_le (f : Fin t → Placement T P G s c) :
    (placementUnion f).card ≤ t * P.verts.card := by
  classical
  calc
    (placementUnion f).card ≤ (univ : Finset (Fin t × P.verts)).card := card_image_le
    _ = _ := by simp

/-- Charge each layer that hits `F` at a nonroot to one of its hits. No vertex
of `F` is charged twice, by the kernel of the bundle. -/
theorem Bundle.card_hitLayers_le (b : Bundle T P G s c A) (F : Finset V) :
    open Classical in
    #{j : Fin A | ∃ x : P.verts, x.val ∉ P.roots ∧ (b.lay j).val x ∈ F} ≤ F.card := by
  classical
  let bad := univ.filter fun j : Fin A ↦ ∃ x : P.verts, x.val ∉ P.roots ∧ (b.lay j).val x ∈ F
  have hit (j : bad) : ∃ x : P.verts, x.val ∉ P.roots ∧ (b.lay j.val).val x ∈ F :=
    (mem_filter.mp j.prop).2
  choose x hx hF using hit
  let charge (j : bad) : F := ⟨(b.lay j.val).val (x j), hF j⟩
  have hi : Injective charge := by
    intro i j he
    have h := ((b.ker i.val j.val (x i) (x j)).mp (congrArg Subtype.val he)).2
    exact Subtype.ext (h.resolve_right (hx i))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective charge hi

/-- Keep exactly the pin values of an ample placement, while making every
nonroot avoid a given set of fewer than `A` forbidden host vertices. -/
theorem Ample.exists_avoiding {f : Placement T P G s c} (ha : Ample A f)
    (F : Finset V) (hF : F.card < A) :
    ∃ g : Placement T P G s c,
      (∀ x : P.verts, x.val ∈ P.roots → g.val x = f.val x) ∧
      ∀ x : P.verts, x.val ∉ P.roots → g.val x ∉ F := by
  classical
  obtain ⟨b, hb⟩ := ha
  have hlt := (b.card_hitLayers_le F).trans_lt hF
  obtain ⟨j, _, hj⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_lt_of_eq hlt (show A = (univ : Finset (Fin A)).card by simp))
  exact ⟨b.lay j, hb j, fun x hx hv ↦ hj (mem_filter.mpr ⟨mem_univ _, x, hx, hv⟩)⟩

/-- Greedy choice for different ample pin tuples. Reserve `F` up front,
including all the tuples' pin values. A chosen nonroot then misses `F` and
*every* vertex in *every other* chosen placement, even one chosen later. -/
theorem select_ample_layers (f : Fin t → Placement T P G s c) (F : Finset V)
    (hpins : ∀ j (x : P.verts), x.val ∈ P.roots → (f j).val x ∈ F)
    (hamp : ∀ j, Ample A (f j)) (hA : F.card + t * P.verts.card < A) :
    ∃ g : Fin t → Placement T P G s c,
      (∀ j (x : P.verts), x.val ∈ P.roots → (g j).val x = (f j).val x) ∧
      (∀ j (x : P.verts), x.val ∉ P.roots → (g j).val x ∉ F) ∧
      Pairwise (fun j k ↦ ∀ x y : P.verts, x.val ∉ P.roots → (g j).val x ≠ (g k).val y) := by
  classical
  induction t generalizing F with
  | zero => exact ⟨Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun {j} ↦ j.elim0⟩
  | succ n ih =>
    obtain ⟨g₀, hpin₀, hoff₀⟩ := (hamp 0).exists_avoiding F (by omega)
    let U := placementUnion fun _ : Fin 1 ↦ g₀
    have memU (x : P.verts) : g₀.val x ∈ U := (mem_placementUnion ..).mpr ⟨0, x, rfl⟩
    have cardU : U.card ≤ P.verts.card := by
      simpa only [one_mul] using card_placementUnion_le (fun _ : Fin 1 ↦ g₀)
    have budget : (F ∪ U).card + n * P.verts.card < A := by
      have := card_union_le F U
      rw [Nat.succ_mul] at hA
      omega
    obtain ⟨g, hpin, hoff, hpair⟩ := ih (f := fun j ↦ f j.succ) (F := F ∪ U)
      (fun j x hx ↦ mem_union_left _ (hpins j.succ x hx)) (fun j ↦ hamp j.succ) budget
    have fresh (j : Fin n) (x y : P.verts) (hx : x.val ∉ P.roots) :
        (g j).val x ≠ g₀.val y := by
      intro he
      apply hoff j x hx
      rw [he]
      exact mem_union_right _ (memU y)
    refine ⟨Fin.cons g₀ g, Fin.forall_fin_succ.mpr ⟨hpin₀, hpin⟩, ?_, ?_⟩
    · exact Fin.forall_fin_succ.mpr ⟨hoff₀, fun j x hx hv ↦ hoff j x hx (mem_union_left _ hv)⟩
    · refine pairwise_fin_succ_iff.mpr ⟨fresh, ?_, hpair⟩
      intro j x y hx he
      change g₀.val x = (g j).val y at he
      by_cases hy : y.val ∈ P.roots
      · apply hoff₀ x hx
        rw [he, hpin j y hy]
        exact hpins j.succ y hy
      · exact fresh j y x hy he.symm

namespace Join

variable (D : Join T s B K a)

/-- The port label as a core vertex. -/
def corePort (i : Fin a) : K.verts := ⟨D.port i, ((D.meet i _).mpr rfl).1⟩

/-- The same port label as a vertex of its arm. -/
def armPort (i : Fin a) : (D.arm i).verts := ⟨D.port i, ((D.meet i _).mpr rfl).2⟩

/-- All images of all layers of all arms, including their anchors. -/
noncomputable def armUnion (branch : ∀ i, Bundle T (D.arm i) G s c M) : Finset V := by
  classical
  exact univ.biUnion fun i ↦ placementUnion (branch i).lay

@[simp] theorem mem_armUnion (branch : ∀ i, Bundle T (D.arm i) G s c M) (v : V) :
    v ∈ D.armUnion branch ↔ ∃ (i : Fin a) (m : Fin M) (x : (D.arm i).verts), ((branch i).lay m).val x = v := by
  classical
  simp [armUnion]

theorem card_armUnion_le (branch : ∀ i, Bundle T (D.arm i) G s c M) :
    (D.armUnion branch).card ≤ ∑ i, M * (D.arm i).verts.card := by
  classical
  exact card_biUnion_le.trans (sum_le_sum fun i _ ↦ card_placementUnion_le (branch i).lay)

/-- Reserve the arms, all rows (in particular all future pins), and the core
placements already chosen. No dependence on the size of the host is needed. -/
def glueBudget (t M : ℕ) : ℕ := (∑ i, M * (D.arm i).verts.card) + t * K.verts.card + t * K.verts.card

/-- Agreement at the ports is all that is needed to paste the vertex maps. -/
private theorem paste (core : K.verts → V) (arm : ∀ i, (D.arm i).verts → V)
    (hp : ∀ i, core (D.corePort i) = arm i (D.armPort i)) :
    ∃ f : B.verts → V,
      (∀ x (hx : x.val ∈ K.verts), f x = core ⟨x.val, hx⟩) ∧
      ∀ i x (hx : x.val ∈ (D.arm i).verts), f x = arm i ⟨x.val, hx⟩ := by
  classical
  have agree (i : Fin a) (x : X) (hk : x ∈ K.verts) (ha : x ∈ (D.arm i).verts) :
      core ⟨x, hk⟩ = arm i ⟨x, ha⟩ := by
    obtain rfl := (D.meet i x).mp ⟨hk, ha⟩
    exact hp i
  have lift (x : B.verts) : ∃ v : V,
      (∀ hk : x.val ∈ K.verts, v = core ⟨x.val, hk⟩) ∧
      ∀ i (ha : x.val ∈ (D.arm i).verts), v = arm i ⟨x.val, ha⟩ := by
    rcases D.cover x.val x.prop with hk | ⟨i, ha⟩
    · exact ⟨core ⟨_, hk⟩, fun _ ↦ rfl, fun i hi ↦ agree i x.val hk hi⟩
    · refine ⟨arm i ⟨_, ha⟩, fun hk ↦ (agree i x.val hk ha).symm, ?_⟩
      intro i' ha'
      have h : i = i' := by
        by_contra hn
        exact disjoint_left.mp (D.arm_disj hn) ha ha'
      subst i'
      rfl
  choose f hc ha using lift
  exact ⟨f, hc, fun i x ↦ ha x i⟩

/-- Give every port to its arm. On the remaining core the additional pins
have disappeared: every core pin there is a true root. -/
private theorem owner (x : B.verts) :
    (x.val ∈ K.verts ∧ (x.val ∈ K.roots → x.val ∈ B.roots)) ∨
      ∃ i, x.val ∈ (D.arm i).verts := by
  classical
  by_cases h : ∃ i, x.val ∈ (D.arm i).verts
  · exact .inr h
  · have hk := (D.cover x.val x.prop).resolve_right h
    refine .inl ⟨hk, fun hr ↦ ((D.k_root _ hk).mp hr).resolve_right ?_⟩
    rintro ⟨i, he⟩
    exact h ⟨i, he ▸ (D.armPort i).prop⟩

/-- Assemble already separated core placements. The core kernel and the mixed
noncollision hypothesis are used only on the core labels owned by no arm. -/
private theorem assemble
    (g : Fin t → Placement T K G s c) (branch : ∀ i, Bundle T (D.arm i) G s c M)
    (key : Fin a → (Fin t ↪ Fin M))
    (hport : ∀ j i, (g j).val (D.corePort i) = ((branch i).lay (key i j)).val (D.armPort i))
    (hfix : ∀ j k (x : K.verts), x.val ∈ B.roots → (g j).val x = (g k).val x)
    (hcore : ∀ j k (x y : K.verts), (x.val ∈ K.roots → x.val ∈ B.roots) →
      (y.val ∈ K.roots → y.val ∈ B.roots) → (g j).val x = (g k).val y →
        x.val = y.val ∧ (j = k ∨ x.val ∈ B.roots))
    (hmixed : ∀ j (x : K.verts), (x.val ∈ K.roots → x.val ∈ B.roots) →
      ∀ i k (y : (D.arm i).verts), (g j).val x ≠ ((branch i).lay (key i k)).val y)
    (hsep : ∀ i i', i ≠ i' → ∀ m n (x : (D.arm i).verts) (y : (D.arm i').verts),
      ((branch i).lay m).val x ≠ ((branch i').lay n).val y) :
    ∃ b : Bundle T B G s c t,
      (∀ j (x : K.verts), (b.lay j).val ⟨x.val, D.k_sub x.prop⟩ = (g j).val x) ∧
      ∀ j i (x : (D.arm i).verts),
        (b.lay j).val ⟨x.val, D.a_sub i x.prop⟩ = ((branch i).lay (key i j)).val x := by
  classical
  choose f hc ha using fun j ↦ D.paste (g j).val
    (fun i ↦ ((branch i).lay (key i j)).val) (hport j)
  have pull (j k : Fin t) (x y : B.verts) (he : f j x = f k y) :
      x = y ∧ (j = k ∨ x.val ∈ B.roots) := by
    rcases D.owner x with ⟨hx, ox⟩ | ⟨i, hx⟩ <;> rcases D.owner y with ⟨hy, oy⟩ | ⟨i', hy⟩
    · rw [hc j x hx, hc k y hy] at he
      obtain ⟨hxy, hr⟩ := hcore j k ⟨x.val, hx⟩ ⟨y.val, hy⟩ ox oy he
      exact ⟨Subtype.ext hxy, hr⟩
    · rw [hc j x hx, ha k i' y hy] at he
      exact (hmixed j ⟨x.val, hx⟩ ox i' k ⟨y.val, hy⟩ he).elim
    · rw [ha j i x hx, hc k y hy] at he
      exact (hmixed k ⟨y.val, hy⟩ oy i j ⟨x.val, hx⟩ he.symm).elim
    · rw [ha j i x hx, ha k i' y hy] at he
      by_cases hii : i = i'
      · subst i'
        obtain ⟨hxy, hr⟩ := ((branch i).ker (key i j) (key i k) ⟨x.val, hx⟩ ⟨y.val, hy⟩).mp he
        exact ⟨Subtype.ext (congrArg (fun z : (D.arm i).verts ↦ z.val) hxy),
          hr.imp (fun e ↦ (key i).injective e) ((D.a_root i _ hx).mp)⟩
      · exact (hsep i i' hii _ _ _ _ he).elim
  have fixed (j k : Fin t) (x : B.verts) (hr : x.val ∈ B.roots) : f j x = f k x := by
    rcases D.cover x.val x.prop with hk | ⟨i, hi⟩
    · rw [hc j x hk, hc k x hk]
      exact hfix j k ⟨_, hk⟩ hr
    · rw [ha j i x hi, ha k i x hi]
      exact ((branch i).ker _ _ ⟨_, hi⟩ ⟨_, hi⟩).mpr ⟨rfl, .inr ((D.a_root _ _ hi).mpr hr)⟩
  have edge (j : Fin t) {x y : B.verts} (e : (Shape B T).Adj x y) : G.Adj (f j x) (f j y) := by
    rcases D.edge_cover x.val x.prop y.val y.prop e with ⟨hx, hy⟩ | ⟨i, hx, hy⟩
    · rw [hc j x hx, hc j y hy]
      exact (g j).val.toHom.map_adj (v := ⟨x.val, hx⟩) (w := ⟨y.val, hy⟩) e
    · rw [ha j i x hx, ha j i y hy]
      exact ((branch i).lay (key i j)).val.toHom.map_adj (v := ⟨x.val, hx⟩) (w := ⟨y.val, hy⟩) e
  have shore (j : Fin t) (x : B.verts) : c (f j x) = s x := by
    rcases D.cover x.val x.prop with hk | ⟨i, hi⟩
    · rw [hc j x hk]
      exact (g j).prop ⟨_, hk⟩
    · rw [ha j i x hi]
      exact ((branch i).lay (key i j)).prop ⟨_, hi⟩
  let lay (j : Fin t) : Placement T B G s c :=
    ⟨⟨⟨f j, fun e ↦ edge j e⟩, fun {x y} he ↦ (pull j j x y he).1⟩, shore j⟩
  have ker (j k : Fin t) (x y : B.verts) :
      f j x = f k y ↔ x = y ∧ (j = k ∨ x.val ∈ B.roots) := by
    refine ⟨pull j k x y, ?_⟩
    rintro ⟨rfl, rfl | hr⟩
    · rfl
    · exact fixed j k x hr
  exact ⟨⟨lay, ker⟩, fun j x ↦ hc j _ x.prop, fun j i x ↦ ha j i _ x.prop⟩

/-- Glue a grid of chosen arm layers and ample core rows into a bundle on `B`.
The rows agree with `f₀` on all true roots in the core, and at each extra pin
agree with the selected arm layer. The output retains *every coordinate* of
those arm layers. In particular, if each arm anchor was fixed at the seed
image of its stem, the glued bundle has exactly those prescribed anchors.

The host need not be finite. No positivity assumptions are needed (in
particular the theorem applies to `1 ≤ t`). -/
theorem glue (f₀ : Placement T K G s c)
    (branch : ∀ i, Bundle T (D.arm i) G s c M) (key : Fin a → (Fin t ↪ Fin M))
    (row : Fin t → Placement T K G s c)
    (hsep : ∀ i i', i ≠ i' → ∀ m n (x : (D.arm i).verts) (y : (D.arm i').verts),
      ((branch i).lay m).val x ≠ ((branch i').lay n).val y)
    (havoid : ∀ i m (x : (D.arm i).verts) (y : K.verts), y.val ∈ B.roots →
      ((branch i).lay m).val x ≠ f₀.val y)
    (htrue : ∀ j (x : K.verts), x.val ∈ B.roots → (row j).val x = f₀.val x)
    (hport : ∀ j i, (row j).val (D.corePort i) = ((branch i).lay (key i j)).val (D.armPort i))
    (hamp : ∀ j, Ample A (row j)) (hA : D.glueBudget t M < A) :
    ∃ b : Bundle T B G s c t,
      (∀ j (x : K.verts), x.val ∈ B.roots → (b.lay j).val ⟨x.val, D.k_sub x.prop⟩ = f₀.val x) ∧
      ∀ j i (x : (D.arm i).verts),
        (b.lay j).val ⟨x.val, D.a_sub i x.prop⟩ = ((branch i).lay (key i j)).val x := by
  classical
  let F := D.armUnion branch ∪ placementUnion row
  have hF : F.card + t * K.verts.card < A := by
    apply lt_of_le_of_lt _ hA
    exact Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add (D.card_armUnion_le branch) (card_placementUnion_le row))) _
  obtain ⟨g, hpin, hoff, hpair⟩ := select_ample_layers row F
    (fun j x _ ↦ mem_union_right _ ((mem_placementUnion row _).mpr ⟨j, x, rfl⟩)) hamp hF
  have gtrue (j : Fin t) (x : K.verts) (hx : x.val ∈ B.roots) : (g j).val x = f₀.val x :=
    (hpin j x ((D.k_root x.val x.prop).mpr (.inl hx))).trans (htrue j x hx)
  have gport (j : Fin t) (i : Fin a) :
      (g j).val (D.corePort i) = ((branch i).lay (key i j)).val (D.armPort i) :=
    (hpin j (D.corePort i) ((D.k_root _ (D.corePort i).prop).mpr (.inr ⟨i, rfl⟩))).trans (hport j i)
  have core (j k : Fin t) (x y : K.verts) (ox : x.val ∈ K.roots → x.val ∈ B.roots)
      (oy : y.val ∈ K.roots → y.val ∈ B.roots) (he : (g j).val x = (g k).val y) :
      x.val = y.val ∧ (j = k ∨ x.val ∈ B.roots) := by
    by_cases hjk : j = k
    · subst k
      exact ⟨congrArg Subtype.val ((g j).val.injective he), .inl rfl⟩
    · have hx := ox (Classical.byContradiction fun hn ↦ hpair hjk x y hn he)
      have hy := oy (Classical.byContradiction fun hn ↦ hpair (Ne.symm hjk) y x hn he.symm)
      rw [gtrue j x hx, gtrue k y hy] at he
      exact ⟨congrArg Subtype.val (f₀.val.injective he), .inr hx⟩
  have mixed (j : Fin t) (x : K.verts) (ox : x.val ∈ K.roots → x.val ∈ B.roots)
      (i : Fin a) (k : Fin t) (y : (D.arm i).verts) :
      (g j).val x ≠ ((branch i).lay (key i k)).val y := by
    by_cases hx : x.val ∈ K.roots
    · rw [gtrue j x (ox hx)]
      exact (havoid i _ y x (ox hx)).symm
    · intro he
      exact hoff j x hx (mem_union_left _ ((D.mem_armUnion branch _).mpr ⟨i, key i k, y, he.symm⟩))
  obtain ⟨b, hc, ha⟩ := D.assemble g branch key gport
    (fun j k x hx ↦ (gtrue j x hx).trans (gtrue k x hx).symm) core mixed hsep
  exact ⟨b, fun j x hx ↦ (hc j x).trans (gtrue j x hx), ha⟩

end Join
end Erdos571.Port
