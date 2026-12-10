import Submission.HostSeq

/-!
# Operations on refinements of host sequences

`F.comp T` first takes `F`, then takes `T` inside `F.out`. Its output is
*definitionally* `T.out`, including the vertex types and colors. Arbitrary steps preserve
all the counter-host conditions except density, which a `Ref` carries separately.
-/

namespace Erdos571.HostSeq
open Filter SimpleGraph

namespace Step

/-- Keep every index and every edge. -/
def id (S : HostSeq) : S.Step where
  index := fun i => i
  strict := strictMono_id
  G := S.G
  le _ := le_rfl

/-- Change only the indices, not the graphs. -/
def subseq (S : HostSeq) (s : ℕ → ℕ) (hs : StrictMono s) : S.Step where
  index := s
  strict := hs
  G i := S.G (s i)
  le _ := le_rfl

variable {S : HostSeq} (F : S.Step)

/-- Compose restrictions on the original vertex labels; no relabeling is involved. -/
def comp (T : F.out.Step) : S.Step where
  index := F.index ∘ T.index
  strict := F.strict.comp T.strict
  G := T.G
  le i := (T.le i).trans (F.le (T.index i))

@[simp] theorem id_index (S : HostSeq) (i : ℕ) : (id S).index i = i := rfl
@[simp] theorem id_out (S : HostSeq) : (id S).out = S := rfl
@[simp] theorem subseq_index (s : ℕ → ℕ) (hs : StrictMono s) : (subseq S s hs).index = s := rfl
@[simp] theorem subseq_G (s : ℕ → ℕ) (hs : StrictMono s) (i : ℕ) :
    (subseq S s hs).G i = S.G (s i) := rfl
@[simp] theorem comp_index (T : F.out.Step) (i : ℕ) :
    (F.comp T).index i = F.index (T.index i) := rfl
@[simp] theorem comp_G (T : F.out.Step) : (F.comp T).G = T.G := rfl
@[simp] theorem comp_out (T : F.out.Step) : (F.comp T).out = T.out := rfl
@[simp] theorem id_comp : (id S).comp F = F := rfl
@[simp] theorem comp_id : F.comp (id F.out) = F := rfl
theorem comp_assoc (T : F.out.Step) (U : T.out.Step) : (F.comp T).comp U = F.comp (T.comp U) := rfl

@[simp] theorem out_n (i : ℕ) : F.out.n i = S.n (F.index i) := rfl
@[simp] theorem out_D (i : ℕ) : F.out.D i = S.D (F.index i) := rfl
@[simp] theorem out_G (i : ℕ) : F.out.G i = F.G i := rfl
@[simp] theorem out_color (i : ℕ) : F.out.color i = S.color (F.index i) := rfl

theorem eventually_index {P : ℕ → Prop} (h : ∀ᶠ i in atTop, P i) :
    ∀ᶠ i in atTop, P (F.index i) := F.strict.tendsto_atTop.eventually h

theorem dense_subseq (h : S.Dense) (s : ℕ → ℕ) (hs : StrictMono s) :
    (subseq S s hs).out.Dense := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, hs.tendsto_atTop.eventually hC⟩

theorem bounded (h : S.Bounded) : F.out.Bounded := by
  classical
  intro i v
  exact (degree_le_of_le (F.le i)).trans (h (F.index i) v)

theorem grows {x : ℝ} (h : S.Grows x) : F.out.Grows x :=
  fun A => F.eventually_index (h A)

theorem tendsto_n (h : Tendsto S.n atTop atTop) : Tendsto F.out.n atTop atTop :=
  h.comp F.strict.tendsto_atTop

theorem tendsto_D (h : Tendsto S.D atTop atTop) : Tendsto F.out.D atTop atTop :=
  h.comp F.strict.tendsto_atTop

theorem free {W : Type*} {H : SimpleGraph W} (h : ∀ i, H.Free (S.G i)) : ∀ i, H.Free (F.out.G i) :=
  fun i hc => h (F.index i) (hc.mono_right (F.le i))

/-- The hereditary part of the conclusion of `Erdos571.exists_counterHost`. -/
theorem subherit {x : ℝ} {W : Type*} {H : SimpleGraph W} (hb : S.Bounded) (hg : S.Grows x)
    (hn : Tendsto S.n atTop atTop) (hD : Tendsto S.D atTop atTop) (hf : ∀ i, H.Free (S.G i)) :
    F.out.Bounded ∧ F.out.Grows x ∧ Tendsto F.out.n atTop atTop ∧
      Tendsto F.out.D atTop atTop ∧ ∀ i, H.Free (F.out.G i) :=
  ⟨F.bounded hb, F.grows hg, F.tendsto_n hn, F.tendsto_D hD, F.free hf⟩

end Step

namespace Ref
variable {S : HostSeq}

/-- Project the output without having to write the subtype projection. -/
abbrev out (F : S.Ref) : HostSeq := F.val.out

theorem dense (F : S.Ref) : F.out.Dense := F.property

def id (S : HostSeq) (h : S.Dense) : S.Ref := ⟨Step.id S, h⟩

def subseq (S : HostSeq) (s : ℕ → ℕ) (hs : StrictMono s) (h : S.Dense) : S.Ref :=
  ⟨Step.subseq S s hs, Step.dense_subseq h s hs⟩

def comp (F : S.Ref) (T : F.out.Ref) : S.Ref := ⟨F.val.comp T.val, T.dense⟩

@[simp] theorem id_out (S : HostSeq) (h : S.Dense) : (id S h).out = S := rfl
@[simp] theorem comp_out (F : S.Ref) (T : F.out.Ref) : (F.comp T).out = T.out := rfl

theorem subherit (F : S.Ref) {x : ℝ} {W : Type*} {H : SimpleGraph W}
    (hb : S.Bounded) (hg : S.Grows x) (hn : Tendsto S.n atTop atTop)
    (hD : Tendsto S.D atTop atTop) (hf : ∀ i, H.Free (S.G i)) :
    F.out.Bounded ∧ F.out.Grows x ∧ Tendsto F.out.n atTop atTop ∧
      Tendsto F.out.D atTop atTop ∧ ∀ i, H.Free (F.out.G i) :=
  F.val.subherit hb hg hn hD hf

end Ref
end Erdos571.HostSeq
