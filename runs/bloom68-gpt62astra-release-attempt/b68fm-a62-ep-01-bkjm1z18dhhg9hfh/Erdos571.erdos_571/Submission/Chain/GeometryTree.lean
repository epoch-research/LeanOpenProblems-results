import Submission.Chain.GeometryCard
import Submission.Chain.GeometrySubsets

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Directed exploration from the leftmost site covers the guard. It gives the
cut condition of `Form.Conn`; injectivity of the destination map then gives
the Euler count, for arbitrary multiplicities and all four boundary choices. -/
namespace SC
open Finset
open scoped Classical
noncomputable section

private theorem follow_path {Q : ℕ → Prop} {k : ℕ} (v : ℕ → ℕ) (h₀ : Q (v 0))
    (hs : ∀ j < k, Q (v j) → Q (v (j+1))) : ∀ j ≤ k, Q (v j) := by
  intro j; induction j with
  | zero => exact fun _ ↦ h₀
  | succ j ih => intro hj; exact hs j hj (ih (by omega))

private theorem conn_of_vertex_induction {P : Form} {r : ℕ} (hval : P.Valid)
    (visit : ∀ Q : ℕ → Prop, Q r → (∀ x y, (x,y)∈P.edges → Q x → Q y) →
      ∀ x ∈ P.verts, Q x) : P.Conn := by
  intro S hS hne
  obtain ⟨hsub,hstrict⟩ := Finset.ssubset_iff_subset_ne.mp hS
  by_contra hcut
  have agree (x y : ℕ) (he : (x,y) ∈ P.edges) : x∈S ↔ y∈S := by
    obtain ⟨hx,hy,_⟩ := hval.2 _ he
    constructor
    · intro hx'; by_contra hy'
      exact hcut ⟨x,hx',y,mem_sdiff.mpr ⟨hy,hy'⟩,Or.inl he⟩
    · intro hy'; by_contra hx'
      exact hcut ⟨y,hy',x,mem_sdiff.mpr ⟨hx,hx'⟩,Or.inr he⟩
  have all := visit (fun v ↦ v∈S ↔ r∈S) Iff.rfl (fun x y he h ↦ (agree x y he).symm.trans h)
  obtain ⟨z,hz⟩ := hne
  have hr := (all _ (hsub hz)).mp hz
  exact hstrict (Subset.antisymm hsub (fun x hx ↦ (all x hx).mpr hr))

theorem path_conn (d) : (pathForm d).Conn := by
  refine conn_of_vertex_induction (r:=0) (path_valid d) ?_
  intro Q h₀ step x hx
  exact follow_path (fun j ↦ j) h₀ (fun j hj ↦ step j (j+1) (mem_path_edges.mpr ⟨hj,rfl⟩))
    x (mem_path_verts.mp hx)

theorem path_tree (d : ℕ) : (pathForm d).Tree := ⟨path_valid d,path_conn d,by simp⟩

variable {k l h : ℕ} {m : ℕ → ℕ} {bl br : Bool}
local notation "G" => guard k m l h bl br
local notation "S" => roleSites l h
local notation "J" => railIdx l h bl br

/-- Oriented induction, not just undirected connectedness. -/
theorem guard_vertex_induction (hk : 0<k) (hh : 0<h) (hl : bl=true → 0<l) (Q : ℕ → Prop)
    (h₀ : Q (site (l-bl.toNat))) (step : ∀ x y, (x,y)∈(G).edges → Q x → Q y) :
    ∀ x ∈ (G).verts, Q x := by
  have along (i) (hi : i∈J) (hs : Q (site i)) : ∀ j ≤ k, Q (rail k i j) :=
    follow_path _ hs (fun _ hj ↦ step _ _ (railEdge_mem_guard_iff.mpr ⟨hi,hj⟩))
  have sites (i) (hi : l-bl.toNat ≤ i) : i < l+h+br.toNat → Q (site i) := by
    induction i, hi using Nat.le_induction with
    | base => exact fun _ ↦ h₀
    | succ t ht ih =>
      intro he
      have hj := (mem_railIdx_interval hh hl).mpr ⟨ht,he⟩
      simpa only [rail_end hk] using along t hj (ih (by omega)) k le_rfl
  have onS (i) (hs : i∈S) : Q (site i) := by
    rw [mem_roleSites] at hs; exact sites i (by omega) (by omega)
  intro x hx
  rcases mem_guard_verts_raw.mp hx with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩|⟨i,hi,a,ha,j,hj,rfl⟩|⟨i,hi,j,hj,rfl⟩
  · exact onS i hi
  · exact step _ _ (pinEdge_mem_guard_iff.mpr hi) (onS i hi)
  · exact follow_path (leg i a) (onS i hi) (fun t ht ↦ step _ _ (legEdge_mem_guard_iff.mpr ⟨hi,ha,ht⟩)) j hj
  · have ht := (mem_railIdx_interval hh hl).mp hi
    exact along i hi (sites i ht.1 (by omega)) j hj

theorem guard_conn (hk : 0<k) (hh : 0<h) (hl : bl=true → 0<l) : (G).Conn :=
  conn_of_vertex_induction (guard_valid_of_pos hk hh hl) (guard_vertex_induction hk hh hl)

theorem guard_start_notMem_image_snd (hh : 0<h) (hl : bl=true → 0<l) :
    site (l-bl.toNat) ∉ (G).edges.image Prod.snd := by
  rintro hmem; obtain ⟨e,he,eq⟩ := mem_image.mp hmem
  rcases mem_guard_edges_iff.mp he with ⟨i,_,rfl⟩|⟨i,_,a,_,j,_,rfl⟩|⟨i,hi,j,_,rfl⟩
  · exact pin_ne_site _ _ eq
  · exact arm_ne_site _ _ _ _ eq
  · have ht := (mem_railIdx_interval hh hl).mp hi
    change rail k i (j+1) = site (l-bl.toNat) at eq
    rcases rail_eq_site_iff.mp eq with ⟨_,_⟩|⟨_,_,_⟩ <;> omega

theorem guard_verts_eq_insert_image_snd (hk : 0<k) (hh : 0<h) (hl : bl=true → 0<l) :
    (G).verts = insert (site (l-bl.toNat)) ((G).edges.image Prod.snd) := by
  apply Subset.antisymm
  · exact guard_vertex_induction hk hh hl _ (mem_insert_self ..) fun x y he _ ↦
      mem_insert_of_mem (mem_image_of_mem Prod.snd he)
  · apply insert_subset
    · exact (site_mem_guard_verts_iff hk hh hl).mpr ⟨le_rfl,by omega⟩
    · rintro v hv; obtain ⟨e,he,rfl⟩ := mem_image.mp hv; exact ((guard_valid_of_pos hk hh hl).2 _ he).2.1

theorem guard_edges_card_add_one (hk : 0<k) (hh : 0<h) (hl : bl=true → 0<l) :
    (G).edges.card + 1 = (G).verts.card := by
  rw [guard_verts_eq_insert_image_snd hk hh hl,card_insert_of_notMem (guard_start_notMem_image_snd hh hl),
    card_image_of_injOn guard_snd_injOn]

theorem guard_tree_of_pos (hk : 0<k) (hh : 0<h) (hl : bl=true → 0<l) : (G).Tree :=
  ⟨guard_valid_of_pos hk hh hl,guard_conn hk hh hl,guard_edges_card_add_one hk hh hl⟩

theorem guard_tree (hk : 2≤k) (hh : 0<h) (hl : bl=true → 0<l) : (G).Tree :=
  guard_tree_of_pos (by omega) hh hl

theorem chain_tree (hk : 2≤k) (hh : 0<h) : (chain k m l h).Tree := guard_tree hk hh (by simp)

theorem intGuard_tree {a b} (hk : 2≤k) (w : Within a b l h) : (intGuard k m a b l h).Tree :=
  guard_tree hk w.2.1 w.left_pos

end
end SC
