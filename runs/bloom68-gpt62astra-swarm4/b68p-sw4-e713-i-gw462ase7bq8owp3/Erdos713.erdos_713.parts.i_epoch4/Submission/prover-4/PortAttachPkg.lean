import Submission.PortAssembly
import Submission.PortPackage

/-! # Attaching protected co-witnesses and books from a disjoint package bank -/

namespace E713.Ports

open Finset SimpleGraph
open scoped Classical

/-- A book and an unused mate of high codegree with its root. Several records
may represent the same vertices; the packing hypothesis is on full blocks. -/
structure Protected {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) where
  r : V
  s : V
  hne : r ≠ s
  p : RootBook G r
  out : s ∉ p.foot
  high : d ≤ cdeg G.Adj r s

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {d : ℕ}

namespace Protected

abbrev root (i : Protected G d) : V := i.r
noncomputable def block (i : Protected G d) : Finset V := insert i.r (insert i.s i.p.foot)
noncomputable def common (i : Protected G d) : Finset V := joint G.Adj i.r i.s

@[simp] theorem root_mem_block (i : Protected G d) : i.root ∈ i.block := mem_insert_self ..
@[simp] theorem s_mem_block (i : Protected G d) : i.s ∈ i.block := mem_insert_of_mem (mem_insert_self ..)
theorem foot_subset_block (i : Protected G d) : i.p.foot ⊆ i.block :=
  fun _ h => mem_insert_of_mem (mem_insert_of_mem h)

@[simp] theorem block_card (i : Protected G d) : i.block.card = 31 := by
  have hr : i.r ∉ insert i.s i.p.foot := fun h => (mem_insert.mp h).elim i.hne i.p.root_notMem_foot
  rw [block, card_insert_of_notMem hr, card_insert_of_notMem i.out, i.p.card_foot]

theorem block_card_le (i : Protected G d) : i.block.card ≤ 31 := i.block_card.le

theorem common_card_ge (i : Protected G d) : d ≤ i.common.card := i.high

@[simp] theorem mem_common {i : Protected G d} {x : V} :
    x ∈ i.common ↔ G.Adj i.r x ∧ G.Adj i.s x := mem_joint

end Protected

/-- A one-witness placement on the bank uses each selected package as a unit:
the root labels the corresponding old line or first witness; the mate of a
link package labels its second witness. No port belongs to a banked block. -/
theorem package_plant_contains {q : Finset (Protected G d)} (hq : IsPackagePacking Protected.block q)
    (h : Placement portLayout 1 (packageRel Protected.block Protected.common Protected.root q)) :
    J ⊑ G := by
  let pt (u : Fin 7 × Fin 8) := h.label (portLabel 1 u.1 u.2)
  let line (r : Rt) := h.label (rootLabel (0 : Fin 1) r)
  have has_pkg (r) : ∃ i ∈ q, i.root = line r := by
    obtain ⟨_, hx⟩ := h.root_used 0 r
    obtain ⟨i, hi, he, _⟩ := hx.2
    exact ⟨i, hi, he⟩
  choose pkg hm hline using has_pkg
  have pinj : Function.Injective pkg := by
    intro r s hrs
    apply rootLabel_injective (0 : Fin 1)
    apply h.label.injective
    change line r = line s
    rw [← hline r, ← hline s, hrs]
  have outside (p a r) : pt (p,a) ∉ (pkg r).block := by
    obtain ⟨_, hx⟩ := h.port_used 0 p a
    exact mem_packagePoints.mp hx.1 (pkg r) (hm r)
  have no_port (p a r) {v} (hv : v ∈ (pkg r).block) : pt (p,a) ≠ v :=
    fun he => outside p a r (he.symm ▸ hv)
  -- Equality anywhere in two selected blocks identifies the root roles.
  have same {r s} {v w : V} (hv : v ∈ (pkg r).block) (hw : w ∈ (pkg s).block)
      (he : v = w) : r = s :=
    pinj (hq.eq_of_shared_vertex (hm r) (hm s) (he ▸ hv) hw)
  have root_mate (r s) : (pkg r).r ≠ (pkg s).s := by
    intro he
    have hrs := same (pkg r).root_mem_block (pkg s).s_mem_block he
    subst s; exact (pkg r).hne he
  -- Recover incidence to both ordinary graph vertices of the *same* package.
  have common {r x} (hx : packageRel Protected.block Protected.common Protected.root q x (line r)) :
      x ∈ (pkg r).common := by
    rw [← hline r] at hx
    exact ((hq.rel_root_iff (fun i _ => i.root_mem_block) (hm r) x).mp hx).2
  let val : CoreSlot → V
    | .port p a => pt (p,a)
    | .root r => (pkg r).r
    | .second e => (pkg (.inr e)).s
  have v_inj : Function.Injective val := by
    rintro (⟨p,a⟩|r|e) (⟨q,b⟩|s|e') he
    · have he' : (p,a) = (q,b) := portLabel_injective 1 (h.label.injective he)
      cases he'; rfl
    · exact False.elim (no_port p a s (pkg s).root_mem_block he)
    · exact False.elim (no_port p a (.inr e') (pkg (.inr e')).s_mem_block he)
    · exact False.elim (no_port q b r (pkg r).root_mem_block he.symm)
    · exact congrArg CoreSlot.root (same (pkg r).root_mem_block (pkg s).root_mem_block he)
    · exact False.elim (root_mate r (.inr e') he)
    · exact False.elim (no_port q b (.inr e) (pkg (.inr e)).s_mem_block he.symm)
    · exact False.elim (root_mate s (.inr e) he.symm)
    · exact congrArg CoreSlot.second (Sum.inr.inj
        (same (pkg (.inr e)).s_mem_block (pkg (.inr e')).s_mem_block he))
  let c : CorePlacement G := {
    label := ⟨val, v_inj⟩
    old_inc := fun p l hi => (Protected.mem_common.mp
      (common (r := .inl l) (h.port_old_inc p l hi))).1.symm
    first_inc := fun e p a hi => (Protected.mem_common.mp
      (common (r := .inr e) (h.port_link_inc e p a hi 0))).1.symm
    second_inc := fun e p a hi => (Protected.mem_common.mp
      (common (r := .inr e) (h.port_link_inc e p a hi 0))).2.symm }
  apply c.contains (fun r => (pkg r).p)
  · intro r i hi
    cases i with
    | port p a => exact outside p a r ((pkg r).foot_subset_block hi)
    | root s =>
      have hsr : s = r := same (pkg s).root_mem_block ((pkg r).foot_subset_block hi) rfl
      subst s; exact (pkg r).p.root_notMem_foot hi
    | second e =>
      have her : Sum.inr e = r := same (pkg (.inr e)).s_mem_block ((pkg r).foot_subset_block hi) rfl
      subst r; exact (pkg (.inr e)).out hi
  · intro r s hrs
    exact (hq (hm r) (hm s) (fun he => hrs (pinj he))).mono (pkg r).foot_subset_block
      (pkg s).foot_subset_block

end E713.Ports
