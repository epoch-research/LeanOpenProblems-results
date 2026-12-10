import Submission.Transitions
import Submission.StripGlue

/-!
# Prepending a transition to a stored strip

A transition offers a possibly different prefix for each thinning of its fixed output
fan. Reserve all of those prefixes *off* the output fan before asking for a suffix. The
reserve has a bound depending only on the strip dimensions and the output buffer size,
not on the host index or the taboo set. All joining takes place in the original host.
-/

namespace Erdos571.Spine

open Filter SimpleGraph Finset Function Erdos571.SP

namespace Fan

variable {V : Type*} {m t : ℕ} (A : Fan V m)

theorem mem_verts (v : V) : v ∈ A.verts ↔ v = A.hub ∨ ∃ l, A.leaf l = v := by
  classical
  simp only [verts, mem_insert, mem_image, mem_univ, true_and]

@[simp] theorem card_verts : A.verts.card = m + 1 := by
  classical
  have h : A.hub ∉ univ.image A.leaf := by
    intro hv
    obtain ⟨l, _, hl⟩ := mem_image.mp hv
    exact A.hub_ne l hl.symm
  rw [verts, card_insert_of_notMem h, card_image_of_injective _ A.leaf.injective,
    card_univ, Fintype.card_fin]

@[simp] theorem pick_refl : A.pick (Function.Embedding.refl _) = A := rfl

theorem pick_verts_subset (f : Fin t ↪ Fin m) : (A.pick f).verts ⊆ A.verts := by
  intro v hv
  rcases ((A.pick f).mem_verts v).mp hv with hv | ⟨l, hl⟩
  · exact (A.mem_verts v).mpr (.inl hv)
  · exact (A.mem_verts v).mpr (.inr ⟨f l, hl⟩)

theorem fits_mono {G H : SimpleGraph V} (h : G ≤ H) (hA : A.fits G) : A.fits H :=
  fun l => h (hA l)

end Fan

namespace Strip

variable {V : Type*} {G H : SimpleGraph V} {k r c t : ℕ}

/-- Regard the same labelled strip and actual paths as living in a larger host graph. -/
def mono (P : Strip G k r c t) (h : G ≤ H) : Strip H k r c t where
  g := P.g
  adj := fun i l => h (P.adj i l)
  paths := {
    path := fun e => ⟨(P.paths.path e).val, fun i => h ((P.paths.path e).property i)⟩
    start := P.paths.start
    finish := P.paths.finish
    fresh := P.paths.fresh
    sep := fun {_ _} hn => P.paths.sep hn }

@[simp] theorem state_mono (P : Strip G k r c t) (h : G ≤ H) (i : Fin (r+1)) :
    (P.mono h).state i = P.state i := rfl

@[simp] theorem verts_mono (P : Strip G k r c t) (h : G ≤ H) :
    (P.mono h).verts = P.verts := rfl

/-- A host-independent upper bound: each label uses one vertex, each link at most `k+1`. -/
def footprintBound (k r c t : ℕ) : ℕ :=
  Fintype.card (Node r c t) + Fintype.card (Link r c t) * (k+1)

theorem card_verts_le (P : Strip G k r c t) : P.verts.card ≤ footprintBound k r c t := by
  classical
  have hi (e : Link r c t) : (P.paths.path e).inside.card ≤ k+1 := by
    rw [Path.inside, card_map]
    exact (card_filter_le ..).trans_eq (Fintype.card_fin _)
  exact (card_union_le ..).trans (Nat.add_le_add card_image_le
    (card_biUnion_le_card_mul _ _ _ fun e _ => hi e))

theorem state_verts_subset (P : Strip G k r c t) (i : Fin (r+1)) :
    (P.state i).verts ⊆ P.verts := by
  intro v hv
  rcases ((P.state i).mem_verts v).mp hv with rfl | ⟨l, rfl⟩
  · exact P.label_mem_verts (.hub i)
  · exact P.label_mem_verts (.main i l)

private def singleLabel (A : Fan V t) : Node 0 c t ↪ V where
  toFun
    | .hub _ => A.hub
    | .main _ l => A.leaf l
    | .tip i _ => i.elim0
  inj' := by
    rintro (i | ⟨i, l⟩ | ⟨i, d⟩) (j | ⟨j, l'⟩ | ⟨j, d'⟩) h
    · exact congrArg Node.hub (show i = j from Fin.ext (by omega))
    · exact (A.hub_ne _ h).elim
    · exact j.elim0
    · exact (A.hub_ne _ h.symm).elim
    · rw [show i = j from Fin.ext (by omega), A.leaf.injective h]
    · exact j.elim0
    all_goals exact i.elim0

private theorem noLink (e : Link 0 c t) : False := by
  cases e <;> exact Fin.elim0 ‹Fin 0›

/-- The strip with just one fan state: no tips or links, even for nonzero `c,t`. -/
def single (A : Fan V t) (hA : A.fits G) : Strip G k 0 c t where
  g := singleLabel A
  adj := fun _ l => hA l
  paths := {
    path := fun e => (noLink e).elim
    start := fun e => (noLink e).elim
    finish := fun e => (noLink e).elim
    fresh := fun e => (noLink e).elim
    sep := fun {e _} _ => (noLink e).elim }

@[simp] theorem state_single (A : Fan V t) (hA : A.fits G) (i : Fin (0+1)) :
    (single (k := k) (c := c) A hA).state i = A := rfl

@[simp] theorem verts_single (A : Fan V t) (hA : A.fits G) :
    (single (k := k) (c := c) A hA).verts = A.verts := by
  let P := single (k := k) (c := c) A hA
  apply Subset.antisymm ?_ (P.state_verts_subset 0)
  intro v hv
  rcases (P.mem_verts v).mp hv with ⟨a, rfl⟩ | ⟨e, _⟩
  · apply (A.mem_verts _).mpr
    cases a with
    | hub i => exact .inl rfl
    | main i l => exact .inr ⟨l, rfl⟩
    | tip i _ => exact i.elim0
  · exact (noLink e).elim

end Strip

/-- No transition is needed to store a zero-row suffix. Its input buffer is exactly `t`. -/
theorem Stores.zero {S : HostSeq} (F : S.Step) (b : Bool) (k c t : ℕ) : Stores F b k 0 c t := by
  refine ⟨t, le_rfl, fun _ => Eventually.of_forall fun i A W hA _ hAW _ => ?_⟩
  exact ⟨Function.Embedding.refl _, Strip.single A (A.fits_mono (F.le i) hA), rfl, by simpa using hAW⟩

namespace Offers

variable {V : Type*} {G H : SimpleGraph V} {k r c t m m' : ℕ}
variable {A : Fan V m} {B : Fan V m'} {W : Finset V}

/-- Lift every offered prefix while retaining both fans and every avoidance certificate. -/
theorem mono (ho : Offers G k r c t A B W) (h : G ≤ H) : Offers H k r c t A B W := by
  intro f
  obtain ⟨g, P, h0, hl, hW, hB⟩ := ho f
  exact ⟨g, P.mono h, h0, hl, hW, hB⟩

/-- One strip-sized reserve for every possible ordered output thinning. -/
noncomputable def reserveBound (k r c t m' : ℕ) : ℕ :=
  Fintype.card (Fin t ↪ Fin m') * Strip.footprintBound k r c t

/-- A single enlarged taboo works simultaneously for all later choices of the thinning
and suffix. It excludes no output fan vertices, so it can be passed to `Stores`. -/
theorem exists_join_taboo (ho : Offers G k r c t A B W) (hBW : Disjoint B.verts W) :
    ∃ X : Finset V, W ⊆ X ∧ X.card ≤ W.card + reserveBound k r c t m' ∧ Disjoint B.verts X ∧
      ∀ {s : ℕ} (f : Fin t ↪ Fin m') (Q : Strip G k s c t),
        Q.state 0 = B.pick f → Disjoint Q.verts X →
          ∃ (g : Fin t ↪ Fin m) (R : Strip G k (r+s) c t),
            R.state 0 = A.pick g ∧ R.state (Fin.last (r+s)) = Q.state (Fin.last s) ∧
              Disjoint R.verts W := by
  classical
  unfold Offers at ho
  choose g P h0 hl hPW hPB using ho
  let U := univ.biUnion fun f => (P f).verts
  have hU : U.card ≤ reserveBound k r c t m' :=
    card_biUnion_le_card_mul _ _ _ fun f _ => (P f).card_verts_le
  have hX : (W ∪ (U \ B.verts)).card ≤ W.card + reserveBound k r c t m' :=
    (card_union_le ..).trans (Nat.add_le_add_left ((card_le_card sdiff_subset).trans hU) _)
  refine ⟨W ∪ (U \ B.verts), subset_union_left, hX, disjoint_union_right.mpr ⟨hBW, disjoint_sdiff⟩, ?_⟩
  intro s f Q hQ0 hQX
  have allowed : ∀ v ∈ (P f).verts, v ∈ Q.verts → v ∈ ((P f).state (Fin.last r)).verts := by
    intro v hp hq
    rw [hl f]
    apply hPB f v hp
    by_contra hv
    have hu : v ∈ U := mem_biUnion.mpr ⟨f, mem_univ _, hp⟩
    exact disjoint_left.mp hQX hq (mem_union_right _ (mem_sdiff.mpr ⟨hu, hv⟩))
  obtain ⟨R, hR0, hRl, hRV⟩ := (P f).exists_join Q ((hl f).trans hQ0.symm) allowed
  have hQW : Disjoint Q.verts W := hQX.mono_right subset_union_left
  exact ⟨g f, R, hR0.trans (h0 f), hRl, (disjoint_union_left.mpr ⟨hPW f, hQW⟩).mono_left hRV⟩

end Offers

/-- A stored suffix survives further edge and index restrictions on its input graph:
its paths still live in `S`, not in the restricted graph. -/
theorem Stores.refine {S : HostSeq} (F : S.Step) (T : F.out.Step) {b : Bool} {k s c t : ℕ}
    (hos : Stores F b k s c t) : Stores (F.comp T) b k s c t := by
  obtain ⟨M, hM, hs⟩ := hos
  refine ⟨M, hM, fun Z => ?_⟩
  filter_upwards [T.eventually_index (hs Z)] with i hi
  intro A W hA hAb hAW hW
  exact hi A W (A.fits_mono (T.le i) hA) hAb hAW hW

/-- Prepend the transition in `F.out` to the suffix stored in `S`. The old suffix
fixes `m'` first; the transition then fixes `M` independently of `Z`. Only the
*eventual index* for the suffix needs the enlarged cutoff `Z + reserveBound ...`. -/
theorem Stores.prepend {S : HostSeq} (F : S.Step) (T : F.out.Step) {b b' : Bool} {k r s c t : ℕ}
    (hos : Stores F b' k s c t) (hdel : Delivers T b b' k r c t) :
    Stores (F.comp T) b k (r+s) c t := by
  obtain ⟨m', hm', hs⟩ := hos
  obtain ⟨M, hM, hd⟩ := hdel m' hm'
  refine ⟨M, hM, fun Z => ?_⟩
  filter_upwards [hd Z, T.eventually_index (hs (Z + Offers.reserveBound k r c t m'))] with i hdi hsi
  intro A W hA hAb hAW hW
  obtain ⟨B, hB, hBb, hBW, ho⟩ := hdi A W hA hAb hAW hW
  obtain ⟨X, _, hX, hBX, join⟩ := (ho.mono (F.le (T.index i))).exists_join_taboo hBW
  obtain ⟨f, Q, hQ0, hQX⟩ := hsi B X hB hBb hBX (hX.trans (Nat.add_le_add_right hW _))
  obtain ⟨g, R, hR0, _, hRW⟩ := join f Q hQ0 hQX
  exact ⟨g, R, hR0, hRW⟩

end Erdos571.Spine
