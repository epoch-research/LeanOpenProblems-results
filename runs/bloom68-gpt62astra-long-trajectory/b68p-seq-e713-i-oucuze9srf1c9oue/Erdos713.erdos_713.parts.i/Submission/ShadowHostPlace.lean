import Submission.ShadowHostShape
import Submission.ShadowHostPole
import Submission.ShadowHostMark

/-! Greedy private placement on six supported side stars. The spoke
coordinates are indexed by actual neighbors of the entry, not formal flags. -/
namespace Shadow713.Host
open Finset Function SimpleGraph LinearRemoval Marked
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {V : Type} [Fintype V] {G : SimpleGraph V} {p : V}

def header (x : Fin 7 → Point G p) : Header → V :=
  Sum.elim (fun ib ↦ if ib.2 then spoke G p (x ib.1) else (x ib.1).val) (fun _ ↦ p)

def packet (t : Fin 3 → Point G p) (b : V) : Packet → V := Option.elim' b (fun i ↦ spoke G (t i) b)

def pool₃ (t : Fin 3 → Point G p) := (raw G p).pool (tripleSet t)

theorem on_row {t : Fin 3 → Point G p} {b : V} (hb : b ∈ pool₃ t) (i : Fin 3) : t i ∈ (raw G p).block b := by
  simp only [pool₃,Trace.pool,mem_filter,mem_univ,true_and] at hb
  apply hb; simp only [tripleSet,mem_image]; exact ⟨i,mem_univ _,rfl⟩

theorem row_rod {t : Fin 3 → Point G p} {b : V} (hb : b ∈ pool₃ t) (i : Fin 3) :
    G.Adj (t i).val (packet t b (some i)) ∧ G.Adj b (packet t b (some i)) :=
  spoke_edges (safe_swap (mem_block.mp (on_row hb i)).2)

theorem header_inj {x : Fin 7 → Point G p} (hx : Injective x) (hr : Injective (fun i ↦ spoke G p (x i))) : Injective (header x) := by
  have sep (i j : Fin 7) : (x i).val ≠ spoke G p (x j) := fun e ↦ (x i).property.2.1 (e ▸ (spoke_edges (x j).property).1)
  apply Injective.sumElim
  · rintro ⟨i,(_|_)⟩ ⟨j,(_|_)⟩ he
    · exact Prod.ext (hx (Subtype.ext he)) rfl
    · exact (sep i j he).elim
    · exact (sep j i he.symm).elim
    · exact Prod.ext (hr he) rfl
  · exact fun _ _ _ ↦ Subsingleton.elim ..
  · rintro ⟨i,(_|_)⟩ _
    · exact (x i).property.1.symm
    · exact (spoke_edges (x i).property).1.ne.symm

theorem packet_inj (sqf : SquareFree G) {t : Fin 3 → Point G p} {b : V} (ht : Injective t) (hb : b ∈ pool₃ t) : Injective (packet t b) := by
  rintro (i|i) (j|j) h
  · rfl
  · exact ((row_rod hb j).2.ne h).elim
  · exact ((row_rod hb i).2.ne.symm h).elim
  · by_contra d
    have hne : t i ≠ t j := ht.ne (fun he ↦ d (congrArg some he))
    change spoke G (t i) b = spoke G (t j) b at h
    rw [← spoke_swap sqf (mem_block.mp (on_row hb i)).2,← spoke_swap sqf (mem_block.mp (on_row hb j)).2] at h
    exact spokes_differ sqf hne (on_row hb i) (on_row hb j) h

theorem slot_inj (sqf : SquareFree G) {t : Fin 3 → Point G p} (ht : Injective t) (a : Packet) :
    Set.InjOn (fun b ↦ packet t b a) (pool₃ t) := by
  cases a with
  | none => exact injective_id.injOn
  | some i =>
    obtain ⟨j,hj⟩ := exists_ne i
    apply (first_inj sqf (t i) (t j)).mono
    intro b hb; exact pool_centre sqf (ht.ne hj.symm) (on_row hb i) (on_row hb j)

theorem assemble_sides {x : Fin 7 → Point G p} (f : Fin 6 → Packet → V)
    (hf : ∀ i, ∃ b ∈ pool₃ (x ∘ sideRows i), f i = packet (x ∘ sideRows i) b)
    (hi : Injective (Sum.elim (header x) (uncurry f))) : Nonempty (OpenLift G (Subtype.val ∘ x)) := by
  refine ⟨⟨_,hi,fun _ ↦ rfl,fun i ↦ ⟨(spoke_edges (x i).property).2,(spoke_edges (x i).property).1⟩,?_⟩⟩
  intro i j; obtain ⟨b,hb,he⟩ := hf i
  change G.Adj _ (f i (some j)) ∧ G.Adj (f i none) (f i (some j)); rw [he]; exact row_rod hb j

theorem thick_place (sqf : SquareFree G) {x : Fin 7 → Point G p} (hx : Injective x)
    (hr : Injective (fun i ↦ spoke G p (x i))) (thick : ∀ i, Trace.H ≤ (pool₃ (x ∘ sideRows i)).card) :
    Nonempty (OpenLift G (Subtype.val ∘ x)) := by
  letI : Nonempty V := ⟨p⟩
  obtain ⟨f,hf,hi⟩ := Moment.allocate (I := Fin 6) (A := Packet) (header x) (header_inj hx hr)
    (fun i f ↦ ∃ b ∈ pool₃ (x ∘ sideRows i), f = packet (x ∘ sideRows i) b) (by
      intro i S hS; let t := x ∘ sideRows i
      have ht := hx.comp (sideRows_linear.1 i)
      have hh : ∃ b ∈ pool₃ t, ∀ a, packet t b a ∉ S := by
        by_contra! hn
        have hc := Marked.by_cover (pool₃ t) (univ : Finset Packet) (fun a ↦ (pool₃ t).filter fun b ↦ packet t b a ∈ S) S.card (by
          intro b hb; obtain ⟨a,ha⟩ := hn b hb; exact ⟨a,mem_univ _,mem_filter.mpr ⟨hb,ha⟩⟩) (fun a _ ↦ pull_cap _ _ _ (slot_inj sqf ht a))
        have hs : S.card ≤ 39 := hS.trans (by decide)
        have := thick i; change 1000 ≤ (pool₃ t).card at this; change _ ≤ 4*S.card at hc; omega
      obtain ⟨b,hb,hf⟩ := hh; exact ⟨_,⟨b,hb,rfl⟩,packet_inj sqf ht hb,hf⟩)
  exact assemble_sides f hf hi

/-- A side packet is disjoint from the *whole* header if every two entries
are nonadjacent. This stronger admissibility test includes all outside entries. -/
theorem head_apart {x : Fin 7 → Point G p} (hn : ∀ i j, ¬ G.Adj (x i).val (x j).val)
    (s : Fin 6) {b : V} (hb : b ∈ pool₃ (x ∘ sideRows s)) : ∀ i a, header x i ≠ packet (x ∘ sideRows s) b a := by
  have far := (mem_block.mp (on_row hb 0)).1
  rintro (⟨i,(_|_)⟩|_) (a|a)
  · intro he; change (x i).val = b at he
    exact far.2.2 (he ▸ (x i).property.2.2.1)
  · intro he; change (x i).val = _ at he; apply hn (sideRows s a) i; rw [he]; exact (row_rod hb a).1
  · intro he; change spoke G p (x i) = b at he; apply far.2.1; rw [← he]; exact (spoke_edges (x i).property).1
  · intro he; change spoke G p (x i) = _ at he; apply far.2.2; refine ⟨_,(spoke_edges (x i).property).1,?_⟩; rw [he]; exact (row_rod hb a).2
  · exact far.1
  · intro he; change p = _ at he; apply far.2.1; rw [he]; exact (row_rod hb a).2.symm

end
end Shadow713.Host
