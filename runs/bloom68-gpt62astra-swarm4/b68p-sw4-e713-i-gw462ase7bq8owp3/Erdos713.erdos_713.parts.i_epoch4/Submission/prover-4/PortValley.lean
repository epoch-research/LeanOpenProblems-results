import Submission.PortPlant
import Submission.PortJ

/-! Small rich wedge mass and an inexpensive protected-pair lock for a `J`-free
bounded-degree host. All estimates here have explicit Nat quantifier order. -/
namespace E713.Ports
open Finset SimpleGraph
open scoped Classical
universe u

theorem relation_degree_bounds {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {R : V → V → Prop} (h : ∀ {x l}, R x l → G.Adj x l) (v : V) :
    (lineNbr R v).card ≤ G.degree v ∧ (pointNbr R v).card ≤ G.degree v := by
  refine ⟨card_le_card ?_, card_le_card ?_⟩
  · intro l hl; exact (G.mem_neighborFinset _ _).mpr (h (mem_lineNbr.mp hl))
  · intro x hx; exact (G.mem_neighborFinset _ _).mpr ((h (mem_pointNbr.mp hx)).symm)

/-- Uniform vanishing of twice-rich wedge mass: `B * mass < n²` eventually for
every fixed `B`, with a fixed bound on maximum degree squared over host size. -/
theorem small_rich_mass (C B : ℕ) (hc : 0 < C) (hb : 0 < B) : ∃ N : ℕ,
    ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ),
    N ≤ Fintype.card V → D^2 ≤ C*Fintype.card V → (∀ v, G.degree v ≤ D) → J.Free G →
    B * wedgeMass (richRel G) 2 < (Fintype.card V)^2 := by
  obtain ⟨N,h⟩ := plant_of_mass.{u,_,_,_,_} portLayout 2 C B (by decide) (by decide) hc hb
  refine ⟨N,fun {V} _ G _ D hn hd hdeg hJ => lt_of_not_ge (fun hmass => ?_)⟩
  have hdg (v) : (lineNbr (richRel G) v).card ≤ D ∧ (pointNbr (richRel G) v).card ≤ D := by
    have ht := relation_degree_bounds (G:=G) (R:=richRel G) (fun h => h.1) v
    exact ⟨ht.1.trans (hdeg _),ht.2.trans (hdeg _)⟩
  obtain ⟨p⟩ := h (richRel G) D hn hd hdg (fun x hx => (G.loopless.irrefl x) hx.1) hmass
  exact hJ (rich_plant_contains p)

private theorem book_mono {V : Type*} {G H : SimpleGraph V} (hle : H ≤ G) (r : V)
    (b : RootBook H r) : ∃ b' : RootBook G r, b.foot = b'.foot :=
  ⟨⟨b.site,b.root_ne,hle b.central, fun i => hle (b.near_adj i), fun i => hle (b.rung i),
    fun i => hle (b.far_adj i)⟩, rfl⟩

private theorem cdeg_mono {V : Type*} [Fintype V] {G H : SimpleGraph V} (hle : H ≤ G) (x y : V) :
    cdeg H.Adj x y ≤ cdeg G.Adj x y := by
  apply card_le_card; intro z hz
  exact mem_joint.mpr <| (mem_joint.mp hz).imp (fun h => hle h) (fun h => hle h)

private theorem Lock_of_pack {V : Type*} [Fintype V] (G : SimpleGraph V) {H : SimpleGraph V}
    (hle : H ≤ G) (d : ℕ) (hd : 0 < d)
    (h : ∀ i : Protected G d, ∃ v ∈ i.block, ∀ w, ¬H.Adj v w) : Locked H d := by
  intro r s hrs hs b
  by_contra hout
  obtain ⟨b',hf⟩ := book_mono hle r b
  let i : Protected G d := ⟨r,s,hrs,b',hf ▸ hout, hs.trans (cdeg_mono hle _ _)⟩
  obtain ⟨v,hv,hn⟩ := h i
  have ha : ∀ x ∈ i.block, ∃ w, H.Adj x w := by
    intro x hx
    change x ∈ insert r (insert s b'.foot) at hx
    simp only [mem_insert, ← hf, RootBook.mem_foot] at hx
    rcases hx with rfl | rfl | ⟨j,rfl⟩
    · exact ⟨_,b.central⟩
    · obtain ⟨z,hz⟩ := card_pos.mp (hd.trans_le hs : 0 < (joint H.Adj r x).card)
      exact ⟨z,(mem_joint.mp hz).2⟩
    · rcases j with ⟨⟩ | (j|j)
      · exact ⟨_,b.central.symm⟩
      · exact ⟨_,(b.near_adj j).symm⟩
      · exact ⟨_,b.far_adj j⟩
  obtain ⟨w, hw⟩ := ha v hv
  exact hn w hw

/-- With maximum degree `D² ≤ Cn`, isolate `< n/B` vertices to protect every
pair of large codegree at the fixed scale `n ≤ B₀ d²`. -/
theorem small_locked_cut (C B B₀ : ℕ) (hc : 0 < C) (hb : 0 < B) (hb₀ : 0 < B₀) : ∃ N : ℕ,
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (D d : ℕ),
    N ≤ Fintype.card V → D^2 ≤ C*Fintype.card V → (∀ v, G.degree v ≤ D) →
    Fintype.card V ≤ B₀*d^2 → 62 ≤ d → J.Free G → ∃ S : Finset V, B*S.card < Fintype.card V ∧
      Locked (packageIsolate G S) d := by
  let A := 8*31*B
  have hA0 : 0 < A := by dsimp [A]; positivity
  let E := 2*B₀*A^2
  have hE : 0 < E := by dsimp [E]; positivity
  obtain ⟨N,hplant⟩ := plant_of_mass.{u,_,_,_,_} portLayout 1 C E (by decide) (by decide) hc hE
  refine ⟨N+B₀*(2*A)^2+1, fun {V} _ _ G _ D d hn hd hdeg hscale hd62 hJ => ?_⟩
  let n := Fintype.card V
  have hn0 : 0 < n := by dsimp [n]; omega
  have hAd : 2*A ≤ d := by
    by_contra! hlt
    have h1 := Nat.mul_le_mul_left B₀ (Nat.pow_le_pow_left hlt.le 2)
    omega
  obtain ⟨p,hp⟩ := exists_maximum_package_packing (Protected.block (G:=G) (d:=d)) Protected.root
    (fun i => i.root_mem_block)
  let S := packageCover Protected.block p
  refine ⟨S, ?_, Lock_of_pack G (packageIsolate_le G S) d (by omega)
    (hp.lock (fun i => ⟨i.r, i.root_mem_block⟩) (le_refl _))⟩
  by_contra! hl
  have hs : S.card ≤ p.card * 31 := packageCover_card_le (fun i _ => i.block_card_le)
  obtain ⟨q,hqp,hbank⟩ := exists_package_bank_of_sizes hp.packing (fun i _ => i.root_mem_block)
    (fun i _ => i.block_card_le) (fun i _ => i.common_card_ge)
  let R := packageRel Protected.block Protected.common Protected.root q
  let I := incidenceCount R
  change p.card * (d-31) ≤ 4*I at hbank
  have hdn : n*d ≤ A*I := calc
    n*d ≤ (B*(p.card*31))*(2*(d-31)) :=
      Nat.mul_le_mul (hl.trans (Nat.mul_le_mul_left B hs)) (by omega)
    _ = 62*B*(p.card*(d-31)) := by ring
    _ ≤ 62*B*(4*I) := Nat.mul_le_mul_left _ hbank
    _ = A*I := by dsimp [A]; ring
  have hI : 2*n ≤ I := by
    apply le_of_mul_le_mul_left (a:=A) _ hA0
    calc A*(2*n) = n*(2*A) := by ac_rfl
         _ ≤ n*d := Nat.mul_le_mul_left _ hAd
         _ ≤ _ := hdn
  have hw := incidenceCount_sq_le_two_mul_wedge R hI
  change I^2 ≤ 2*n*wedgeMass R 1 at hw
  have hmass : n^2 ≤ E*wedgeMass R 1 := by
    apply le_of_mul_le_mul_left (a:=n) _ hn0
    calc n*n^2 ≤ (B₀*d^2)*n^2 := Nat.mul_le_mul_right _ hscale
         _ = B₀*(n*d)^2 := by ring
         _ ≤ B₀*(A*I)^2 := by gcongr
         _ = B₀*A^2*I^2 := by ring
         _ ≤ B₀*A^2*(2*n*wedgeMass R 1) := Nat.mul_le_mul_left _ hw
         _ = _ := by dsimp [E]; ring
  have ha : ∀ {x l}, R x l → G.Adj x l := fun {_ _} h => packageRel_adj (fun i _ _ hi => ((Protected.mem_common.mp hi).1).symm) h
  have hdg (v) : (lineNbr R v).card ≤ D ∧ (pointNbr R v).card ≤ D := by
    have ht := relation_degree_bounds ha v
    exact ⟨ht.1.trans (hdeg _),ht.2.trans (hdeg _)⟩
  obtain ⟨pl⟩ := hplant R D (by omega) hd hdg (fun x h => G.irrefl (ha h)) hmass
  exact hJ <| package_plant_contains (hp.packing.subset hqp) pl

end E713.Ports
#print axioms E713.Ports.small_rich_mass
#print axioms E713.Ports.small_locked_cut
