import Submission.BrushRule
import Submission.Routing

/-!
# Fitting a cap from two brushes

Write the required edge length as `q * l + i`. One brush hosts the true side
of the pattern and supplies the final `i` edges. The other brush supplies a
reservoir of columns; the parity of `q` determines whether the false side is
placed in the rows or in those columns. Only the arm chosen for the current
edge needs to be protected while routing its `q` links.
-/

namespace E571

namespace Brush

variable {X : Type} {G : SimpleGraph X} {Y : Finset X} {M i : ℕ} (F : Brush G Y M i)

private abbrev root : X := F.f (.inl ())

private def children : Fin M ↪ X where
  toFun a := F.f (.inr (.inl a))
  inj' := fun _ _ h => Sum.inl.inj (Sum.inr.inj (F.f.injective h))

private theorem arm_path (a b : Fin M) : Seq.path G (fun j => F.f (brushNode a b j)) := by
  refine ⟨F.f.injective.comp ?_, F.arm a b⟩
  intro j t h
  cases j using Fin.cases <;> cases t using Fin.cases <;> simp_all [brushNode]

/-- If every arm hit `Z` at a positive coordinate, one such hit per arm would
embed `Fin M` in `Z`: the label of a positive node remembers its arm index. -/
private theorem exists_clean_arm (a : Fin M) (Z : Finset X) (hZ : Z.card < M) :
    ∃ b : Fin M, ∀ j : Fin (i + 1), 0 < j.val → F.f (brushNode a b j) ∉ Z := by
  classical
  suffices h : ∃ b : Fin M, ∀ t : Fin i, F.f (.inr (.inr ((a, b), t))) ∉ Z by
    obtain ⟨b, hb⟩ := h
    exact ⟨b, Fin.forall_fin_succ.mpr ⟨by simp, fun t _ => hb t⟩⟩
  by_contra! bad
  choose t ht using bad
  let hit (b : Fin M) : ↥Z := ⟨F.f (.inr (.inr ((a, b), t b))), ht b⟩
  have inj : Function.Injective hit := by
    intro b c h
    have hv : F.f (.inr (.inr ((a, b), t b))) = F.f (.inr (.inr ((a, c), t c))) :=
      congrArg Subtype.val h
    exact congrArg (fun z : (Fin M × Fin M) × Fin i => z.1.2)
      (Sum.inr.inj (Sum.inr.inj (F.f.injective hv)))
  exact hZ.not_ge (by simpa using Fintype.card_le_of_injective hit inj)

end Brush

namespace Pat

/-- Put the true vertices at children of `F`, and the false vertices at the
chosen neighbors `A` of `u`. The latter star is disjoint from all of `F`.
With the spokes in place only the oriented old edges need to be routed. -/
private theorem fits_of_brush_routes (P : Pat) (k : ℕ) (hb : P.Bip) (he : Nonempty P.E)
    {X : Type} {G : SimpleGraph X} {s : X → Bool}
    (hs : ∀ ⦃x y⦄, G.Adj x y → s x ≠ s y) {Y : Finset X} {M i : ℕ}
    (F : Brush G Y M i) (slot : P.V ↪ Fin M) (A : P.V ↪ X) (u : X)
    (hA : ∀ w, G.Adj u (A w)) (hAF : ∀ w z, A w ≠ F.f z) (huF : ∀ z, u ≠ F.f z)
    (routes : ∀ e, CanRoute G (k + 1) (Fintype.card P.V + 2 + Fintype.card P.E * k)
      (A (P.start e)) (F.children (slot (P.stop e)))) : (P.cap k).Fits G s := by
  let B := slot.trans F.children
  let old : P.V ↪ X := ⟨fun w => bif P.col w then B w else A w, by
    intro w z h
    cases hw : P.col w <;> cases hz : P.col z <;> simp only [hw, hz, cond_true, cond_false] at h
    · exact A.injective h
    · exact (hAF w _ h).elim
    · exact (hAF z _ h.symm).elim
    · exact B.injective h⟩
  let hubs : Bool ↪ X := ⟨fun b => bif b then F.root else u, by
    intro a b h
    cases a <;> cases b
    · rfl
    · exact (huF _ h).elim
    · exact (huF _ h.symm).elim
    · rfl⟩
  have old₀ {w : P.V} (hw : P.col w = false) : old w = A w :=
    congrArg (fun c => bif c then B w else A w) hw
  have old₁ {w : P.V} (hw : P.col w = true) : old w = B w :=
    congrArg (fun c => bif c then B w else A w) hw
  apply P.cap_fits_of_canRoute k hb he hs old hubs
  · apply Set.disjoint_range_iff.mpr
    intro w b
    cases hw : P.col w <;> cases b
    · rw [old₀ hw]; exact (hA w).ne.symm
    · rw [old₀ hw]; exact hAF w _
    · rw [old₁ hw]; exact (huF _).symm
    · rw [old₁ hw]; exact (F.spoke (slot w)).ne.symm
  · intro w
    cases hw : P.col w
    · rw [old₀ hw]; exact hA w
    · rw [old₁ hw]; exact F.spoke (slot w)
  · intro e
    rw [old₀ (P.col_start hb e), old₁ (P.col_stop hb e)]
    exact routes e

/-- Two disjoint brushes with a common reservoir of routable rows force the
capped subdivision, without a simplicity assumption on the original pattern. -/
theorem brush_rule (P : Pat) (k l : ℕ) (hb : P.Bip) (he : Nonempty P.E)
    (hl : 2 ≤ l) (hle : l ≤ k + 1) : P.BrushRule k l := by
  classical
  let q := (k + 1) / l
  let i := (k + 1) % l
  let T := Fintype.card P.V + 2 + Fintype.card P.E * k
  have hlpos : 0 < l := by omega
  have hlen : q * l + i = k + 1 := by rw [Nat.mul_comm]; exact Nat.div_add_mod ..
  obtain ⟨M₀, W, chain⟩ := chain_route q l (T + i + 1) (Nat.div_pos hle hlpos) hlpos
  let M := M₀ + T + 1
  have hM₀ : M₀ ≤ M := by dsimp [M]; omega
  have hTM : T < M := by dsimp [M]; omega
  have hVM : Fintype.card P.V ≤ M := by dsimp [M, T]; omega
  refine ⟨M, W, by dsimp [M]; omega, ?_⟩
  intro X _ G s v R Y F H hs hR hv hF hH hFH links
  obtain ⟨slot⟩ : Nonempty (P.V ↪ Fin M) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hVM)
  -- Every child of the depth-zero brush is already a tip.
  let C := Finset.univ.map H.children
  have hC : M₀ ≤ C.card := by simpa [C] using hM₀
  have hCY : C ⊆ Y := by
    intro y hy
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hy
    exact H.tip a a
  have hRC : Disjoint R C := by
    apply Finset.disjoint_right.mpr
    intro y hy
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hy
    exact (hH _).1
  -- Pick the false-side star in the reservoir from which the chain must start.
  obtain ⟨A, u, hA, hAF, huF, hside⟩ : ∃ (A : P.V ↪ X) (u : X),
      (∀ w, G.Adj u (A w)) ∧ (∀ w z, A w ≠ F.f z) ∧ (∀ z, u ≠ F.f z) ∧
      ∀ w, (if q % 2 = 1 then A w ∈ R else A w ∈ C) := by
    by_cases ho : q % 2 = 1
    · obtain ⟨A, hAR⟩ := Function.Embedding.exists_of_card_le_finset (hVM.trans hR)
      have mem (w : P.V) : A w ∈ R := hAR ⟨w, rfl⟩
      exact ⟨A, v, fun w => hv _ (mem w), fun w z h => (hF z).1 (h ▸ mem w),
        fun z => (hF z).2.symm, fun w => by simpa only [if_pos ho] using mem w⟩
    · refine ⟨slot.trans H.children, H.root, fun w => H.spoke (slot w),
        fun w z => (hFH z _).symm, fun z => (hFH z _).symm, ?_⟩
      intro w
      rw [if_neg ho]
      exact Finset.mem_map_of_mem H.children (Finset.mem_univ (slot w))
  apply fits_of_brush_routes P k hb he hs F slot A u hA hAF huF
  intro e Z hZ
  change Z.card ≤ T at hZ
  let a := slot (P.stop e)
  obtain ⟨b, hclean⟩ := F.exists_clean_arm a Z (lt_of_le_of_lt hZ hTM)
  let p : Seq X i := fun j => F.f (brushNode a b j)
  let x := A (P.start e)
  let y := Seq.last p
  have hx : x ∉ Set.range p := by
    rintro ⟨j, hj⟩
    exact hAF (P.start e) (brushNode a b j) hj.symm
  have hsize : (Z ∪ Finset.univ.image p).card ≤ T + i + 1 := by
    have himg : (Finset.univ.image p).card ≤ i + 1 := by
      simpa using (Finset.card_image_le (s := Finset.univ) (f := p))
    exact (Finset.card_union_le ..).trans (by simpa [Nat.add_assoc] using Nat.add_le_add hZ himg)
  have hr : Route G (q * l) x y (Z ∪ Finset.univ.image p) :=
    chain G R C x y _ (hM₀.trans hR) hC hRC (hF _).1 (hAF _ _) (hside _) hsize
      (fun r hr c hc => links r hr c (hCY hc)) (fun r hr => links r hr y (F.tip a b))
  simpa only [hlen] using (route_with_arm (x := x) (y := y) (b := F.children a)
    p (F.arm_path a b) rfl rfl hx hclean hr)

end Pat
end E571
