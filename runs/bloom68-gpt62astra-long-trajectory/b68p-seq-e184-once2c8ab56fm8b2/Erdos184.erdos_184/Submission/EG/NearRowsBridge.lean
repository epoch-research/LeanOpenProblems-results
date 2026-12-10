import Submission.EG.Rows

/-! Lift individual steps of a coarse walk to oriented reserve edges. Used
edges are forbidden across rows; used vertices are forbidden within a row. -/

namespace EG.NearRows

/-- A bridge is stored as an ordered pair; its edge key forgets the orientation. -/
def key (b : Edge) := edge b.1 b.2

def word (b : Edge) : List ℕ := [b.1, b.2]

structure BridgeOK (R : Finset ℕ) (E : Edges) (b : Edge) : Prop where
  left : b.1 ∈ R
  right : b.2 ∈ R
  ne : b.1 ≠ b.2
  mem : key b ∈ inside R E

theorem edge_cases {a b c d : ℕ} (h : edge a b = edge c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  simp only [edge, Prod.mk.injEq] at h
  omega

/-- Avoid `old` globally, and both ports of the bridge must avoid `F`.
Each forbidden port rules out at most `R.card` edges. -/
private theorem fresh_bridge {M i j : ℕ} {W R F : Finset ℕ} {E old : Edges} {f : ℕ → ℕ}
    (ho : On W E) (hij : (coarse M f R E).Adj i j)
    (hroom : old.card + F.card * R.card < M) :
    ∃ b : Edge, BridgeOK R E b ∧ key b ∉ old ∧ b.1 ∉ F ∧ b.2 ∉ F ∧ f b.1 = i ∧ f b.2 = j := by
  let bad := F.biUnion fun v => R.image (edge v)
  have hb : bad.card ≤ F.card * R.card :=
    Finset.card_biUnion_le_card_mul _ _ _ fun _ _ => Finset.card_image_le
  have hcard : (old ∪ bad).card < (between f i j (inside R E)).card :=
    lt_of_lt_of_le (((Finset.card_union_le _ _).trans (Nat.add_le_add_left hb _)).trans_lt hroom) hij.2
  obtain ⟨e, he, hfresh⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨hin, hlabel⟩ := Finset.mem_filter.mp he
  obtain ⟨heE, hx, hy⟩ := Finset.mem_filter.mp hin
  have hlt := (ho e heE).2.2
  have hkey : edge e.1 e.2 = e := by simp [edge, min_eq_left hlt.le, max_eq_right hlt.le]
  have hrev : edge e.2 e.1 = e := (edge_comm ..).trans hkey
  have hn : e ∉ old := fun h => hfresh (Finset.mem_union_left _ h)
  have hoff (v u : ℕ) (hu : u ∈ R) (heq : edge v u = e) : v ∉ F := fun hv =>
    hfresh (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_image.mpr ⟨u, hu, heq⟩⟩))
  have hxF := hoff _ _ hy hkey
  have hyF := hoff _ _ hx hrev
  have forward : key e = e := hkey
  have backward : key (e.2, e.1) = e := hrev
  rcases edge_cases hlabel with ⟨hi, hj⟩ | ⟨hj, hi⟩
  · exact ⟨e, ⟨hx, hy, hlt.ne, by rwa [forward]⟩, by rwa [forward], hxF, hyF, hi, hj⟩
  · exact ⟨(e.2, e.1), ⟨hy, hx, hlt.ne', by rwa [backward]⟩, by rwa [backward], hyF, hxF, hi, hj⟩

/-- Labels at the successive bridge ports track an oriented return route. -/
def Tracks (f : ℕ → ℕ) : ℕ → List Edge → ℕ → Prop
  | i, [], j => i = j
  | i, b :: bs, j => i = f b.1 ∧ Tracks f (f b.2) bs j

theorem length_ports (bs : List Edge) : (bs.flatMap word).length = 2 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.mul_succ]
    exact Nat.add_comm 2 _

/-- Distinct ports in a row preclude even oppositely oriented repetitions of
an edge key. -/
theorem keys_nodup {bs : List Edge} (h : (bs.flatMap word).Nodup) : (bs.map key).Nodup := by
  induction bs with
  | nil => exact List.nodup_nil
  | cons b bs ih =>
    have hn := List.nodup_cons.mp (show (b.1 :: b.2 :: bs.flatMap word).Nodup from h)
    refine List.nodup_cons.mpr ⟨?_, ih (List.nodup_cons.mp hn.2).2⟩
    intro hk
    obtain ⟨c, hc, hcb⟩ := List.mem_map.mp hk
    have hm : b.1 ∈ word c := by
      rcases edge_cases hcb with ⟨hx, _⟩ | ⟨_, hx⟩
      · exact List.mem_cons.mpr (.inl hx.symm)
      · exact List.mem_cons_of_mem _ (List.mem_singleton.mpr hx.symm)
    exact hn.1 (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc, hm⟩))

structure Lift (R : Finset ℕ) (E old : Edges) (f : ℕ → ℕ) (i j n : ℕ) (bs : List Edge) : Prop where
  len : bs.length = n
  tracks : Tracks f i bs j
  ports : (bs.flatMap word).Nodup
  safe : ∀ b ∈ bs, BridgeOK R E b ∧ key b ∉ old

/-- Lift the walk from its tail back towards its start, always excluding the
ports already chosen for its suffix. A stationary walk requires no edges. -/
theorem lift_walk {W R : Finset ℕ} {E old : Edges} {f : ℕ → ℕ} {M L i j : ℕ}
    (ho : On W E) (hroom : old.card + 2 * L * R.card < M)
    (w : (coarse M f R E).Walk i j) (hw : w.length ≤ L) :
    ∃ bs, Lift R E old f i j w.length bs := by
  induction w with
  | nil => exact ⟨[], rfl, rfl, List.nodup_nil, by simp⟩
  | cons hij t ih =>
    have ht : t.length ≤ L := by simp only [SimpleGraph.Walk.length_cons] at hw; omega
    obtain ⟨bs, hs⟩ := ih ht
    let F := (bs.flatMap word).toFinset
    have hF : F.card ≤ 2 * L := by
      rw [List.toFinset_card_of_nodup hs.ports, length_ports, hs.len]
      exact Nat.mul_le_mul_left _ ht
    obtain ⟨b, hb, hn, hx, hy, hi, hj⟩ := fresh_bridge ho hij
      ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hF) _).trans_lt hroom)
    refine ⟨b :: bs, by simp [hs.len], ⟨hi.symm, hj.symm ▸ hs.tracks⟩, ?_, ?_⟩
    · have hx' : b.1 ∉ bs.flatMap word := fun h => hx (List.mem_toFinset.mpr h)
      have hy' : b.2 ∉ bs.flatMap word := fun h => hy (List.mem_toFinset.mpr h)
      change (b.1 :: b.2 :: bs.flatMap word).Nodup
      simp only [List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨hb.ne, hx'⟩, hy', hs.ports⟩
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨hb, hn⟩
      · exact hs.safe _ hc

end EG.NearRows
