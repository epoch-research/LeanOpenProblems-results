import Submission.Block

/-! Substitution of one port block into every slot of another. -/
namespace DSS
namespace Block

variable {O I : Type}

private def curryWord : Word (O × I) →+ (O → Word I) where
  toFun v o i := v (o, i)
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem curryWord_onto : Function.Surjective (curryWord (O := O) (I := I)) :=
  fun w => ⟨fun p => w p.1 p.2, rfl⟩

variable [Fintype O] [Fintype I] {h k : ℕ}
variable (outer : Block O k) (inner : Block I h)

/-- Physical words all of whose rows pass the inner kernel test. -/
private def rowsKer : AddSubgroup (Word (O × I)) :=
  (AddSubgroup.pi Set.univ fun _ : O => inner.ker).comap curryWord

private theorem rowsKer_index :
    (rowsKer (O := O) inner).index = inner.ker.index ^ Fintype.card O := by
  rw [rowsKer, AddSubgroup.index_comap_of_surjective _ curryWord_onto, AddSubgroup.index_pi]
  simp

private def row (v : rowsKer (O := O) inner) (o : O) : inner.ker :=
  ⟨fun i => v.val (o, i), v.property o (Set.mem_univ o)⟩

/-- The vector of inner ports. It is defined on the row kernels, not on all words. -/
private def rowPorts : rowsKer (O := O) inner →+ Word O where
  toFun v o := inner.port (row inner v o)
  map_zero' := funext fun _ => inner.port.map_zero
  map_add' v w := funext fun o => inner.port.map_add (row inner v o) (row inner w o)

omit [Fintype O] in
private theorem rowPorts_onto : Function.Surjective (rowPorts (O := O) inner) := by
  intro t
  choose r hr using fun o : O => inner.onto (t o)
  exact ⟨⟨fun p => (r p.1).val p.2, fun o _ => (r o).property⟩, funext hr⟩

/-- Impose the outer kernel test on the vector of ports, then regard the result
as a subgroup of the physical word lattice. -/
private def composeKer : AddSubgroup (Word (O × I)) :=
  (outer.ker.comap (rowPorts inner)).map (rowsKer inner).subtype

private theorem composeKer_index :
    (composeKer outer inner).index = outer.ker.index * inner.ker.index ^ Fintype.card O := by
  rw [composeKer, AddSubgroup.index_map_subtype,
    AddSubgroup.index_comap_of_surjective _ (rowPorts_onto inner), rowsKer_index]

private def asRows : composeKer outer inner →+ rowsKer (O := O) inner :=
  AddSubgroup.inclusion (AddSubgroup.map_subtype_le (outer.ker.comap (rowPorts inner)))

private def outerWord : composeKer outer inner →+ outer.ker :=
  ((rowPorts inner).comp (asRows outer inner)).codRestrict outer.ker fun v => by
    rcases v with ⟨_, w, hw, rfl⟩
    exact hw

private theorem outerWord_onto : Function.Surjective (outerWord outer inner) := by
  intro t
  obtain ⟨w, hw⟩ := rowPorts_onto inner t.val
  have hm : w ∈ outer.ker.comap (rowPorts inner) := by
    change rowPorts inner w ∈ outer.ker
    rw [hw]
    exact t.property
  exact ⟨⟨w.val, ⟨w, hm, rfl⟩⟩, Subtype.ext hw⟩

/-- Replace each slot of `outer` by a copy of `inner`. Each inner port counts
one outer coordinate, so the resulting physical height is `h * k`. -/
def compose : Block (O × I) (h * k) where
  ker := composeKer outer inner
  index_ne := by
    rw [composeKer_index]
    exact mul_ne_zero outer.index_ne (pow_ne_zero _ inner.index_ne)
  port := outer.port.comp (outerWord outer inner)
  onto := outer.onto.comp (outerWord_onto outer inner)
  read_short v hv := by
    let r (o : O) := row inner (asRows outer inner v) o
    let t := outerWord outer inner v
    have hr (o : O) : Short (r o).val := fun i => hv (o, i)
    have ht : Short t.val := fun o => (inner.read_short _ (hr o)).1
    obtain ⟨hsmall, hheight, hzero⟩ := outer.read_short t ht
    refine ⟨hsmall, ?_, ?_⟩
    · calc
        height v.val = ∑ o, height (r o).val := Fintype.sum_prod_type _
        _ = ∑ o, (h : ℤ) * t.val o :=
          Finset.sum_congr rfl fun o _ => (inner.read_short _ (hr o)).2.1
        _ = (h : ℤ) * height t.val := (Finset.mul_sum ..).symm
        _ = ((h * k : ℕ) : ℤ) * outer.port t := by rw [hheight, Nat.cast_mul, mul_assoc]
    · intro hp
      have ht0 := hzero hp
      funext p
      obtain ⟨o, i⟩ := p
      exact congrFun ((inner.read_short _ (hr o)).2.2 (congrFun ht0 o)) i

theorem compose_index :
    (outer.compose inner).ker.index = outer.ker.index * inner.ker.index ^ Fintype.card O :=
  composeKer_index outer inner

/-- The excess of the outer test is paid once, that of the inner test once per row. -/
theorem compose_excess :
    (outer.compose inner).excess = outer.excess * inner.excess ^ Fintype.card O := by
  simp only [excess, compose_index, Fintype.card_prod, Nat.cast_mul, Nat.cast_pow, div_pow, mul_pow]
  rw [Nat.mul_comm (Fintype.card O), pow_mul]
  field_simp

theorem excess_nonneg : 0 ≤ inner.excess := by
  unfold excess
  positivity

/-- One unrestricted slot with its own coordinate as port. -/
def unit : Block Unit 1 where
  ker := ⊤
  index_ne := by simp
  port := (Pi.evalAddMonoidHom (fun _ : Unit => ℤ) ()).comp (⊤ : AddSubgroup (Word Unit)).subtype
  onto z := ⟨⟨fun _ => z, AddSubgroup.mem_top _⟩, rfl⟩
  read_short v hv := by
    refine ⟨hv (), ?_, ?_⟩
    · change height v.val = (1 : ℤ) * v.val ()
      simp [height]
    · intro hz
      funext u
      cases u
      exact hz

@[simp] theorem unit_excess : unit.excess = 1 := by
  norm_num [excess, unit]

end Block

open Filter Topology in
/-- Fix the outer block first, then choose the inner tolerance using its slot count. -/
theorem near_mul {h k : ℕ} (hk : Near k) (hh : Near h) : Near (h * k) := by
  intro e he
  obtain ⟨a, ha, hae⟩ := exists_between he
  obtain ⟨O, instO, outer, ho⟩ := hk a ha
  have hc : ContinuousAt (fun x : ℝ => outer.excess * x ^ Fintype.card O) 1 := by fun_prop
  have hev : ∀ᶠ x : ℝ in 𝓝 1, outer.excess * x ^ Fintype.card O < e :=
    hc.eventually_lt (g := fun _ => e) continuousAt_const (by simpa using ho.trans_lt hae)
  have hright : ∀ᶠ x : ℝ in 𝓝[>] 1, 1 < x := self_mem_nhdsWithin
  obtain ⟨b, hb, hbe⟩ := (hright.and (hev.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨I, instI, inner, hi⟩ := hh b hb
  refine ⟨O × I, inferInstance, outer.compose inner, ?_⟩
  rw [Block.compose_excess]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ inner.excess_nonneg hi _) outer.excess_nonneg).trans
    hbe.le

theorem near_one : Near 1 := by
  intro e he
  refine ⟨Unit, inferInstance, Block.unit, ?_⟩
  rw [Block.unit_excess]
  exact he.le

end DSS
