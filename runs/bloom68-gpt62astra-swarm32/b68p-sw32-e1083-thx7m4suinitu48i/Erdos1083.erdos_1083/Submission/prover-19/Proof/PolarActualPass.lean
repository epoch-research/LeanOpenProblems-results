import Submission.Proof.PolarGraphPricing
import Submission.Proof.PolarBiHam
import Submission.Proof.PolarCutDeps24

/-! # Polynomial partitions of the two independent endpoint supports

Coordinates need not be injective. Each opposite endpoint supplies one family
of relations on its *whole* fiber of neighbors. The constants precede both the
finite graph and the cut degrees. Wall edge masks use honest nonzero products
with bounded degree, so their geometric rank drop can be checked by the caller.
-/
namespace Polar24.Actual
open Finset MvPolynomial Erdos1083
open scoped Classical
noncomputable section

universe u
abbrev Pt (h : ℕ) := Fin h → ℝ
abbrev Poly (h : ℕ) := MvPolynomial (Fin h) ℝ
abbrev Signs (t : ℕ) := Fin t → Bool

/-- Zero on at least one cut factor has no strict code. -/
def code {d t : ℕ} (F : Fin t → Poly d) (z : Pt d) : Option (Signs t) :=
  if eval z (∏ l, F l) = 0 then none else some (Partition.strictSignPattern F z)

@[simp] theorem code_none {d t : ℕ} (F : Fin t → Poly d) (z : Pt d) :
    code F z = none ↔ eval z (∏ l, F l) = 0 := by simp [code]

theorem code_some {d t : ℕ} (F : Fin t → Poly d) (z : Pt d) (s : Signs t) :
    code F z = some s ↔ HamCut.Partition.InSignCell F s z := by
  have H := TraceCells.inSignCell_iff F s z
  change _ ↔ TraceCells.InSignCell F s z
  rw [H]
  by_cases H : eval z (∏ l, F l) = 0
  · simp [code, H]
  · rw [code, if_neg H, Option.some.injEq, and_iff_right H]
    exact eq_comm

/-- Domain for the cutting rule (colored vertex lists and selected edge labels). -/
structure Instance (A B L : Type u) where
  X : Finset A
  Y : Finset B
  E : Finset L
  src : L → A
  dst : L → B
  src_mem : ∀ e ∈ E, src e ∈ X
  dst_mem : ∀ e ∈ E, dst e ∈ Y

variable {A B L : Type u} {h j k l : ℕ} (I : Instance A B L)

def Instance.ofPairs (X : Finset A) (Y : Finset B) (E : Finset (A × B)) (he : E ⊆ X ×ˢ Y) :
    Instance A B (A × B) where
  X := X
  Y := Y
  E := E
  src := Prod.fst
  dst := Prod.snd
  src_mem := fun _ he' => (mem_product.mp (he he')).1
  dst_mem := fun _ he' => (mem_product.mp (he he')).2

def pass {t : ℕ} (p : A → Pt h) (F : Fin t → Poly h) : Graph.Pass A B L (Signs t) where
  X := I.X
  Y := I.Y
  E := I.E
  src := I.src
  dst := I.dst
  c x := code F (p x)
  U := univ
  src_mem := I.src_mem
  dst_mem := I.dst_mem
  complete := fun _ _ _ _ => mem_univ _

/-- Locations of all red endpoints seen by the fixed blue label. -/
def fiber {d : ℕ} (E : Finset L) (toX : L → A) (toY : L → B) (x : A → Pt d) (b : B) : Finset (Pt d) :=
  (E.filter fun e => toY e = b).image fun e => x (toX e)

private theorem dep_subset {d n D : ℕ} {E T : Finset (Pt d)} (he : T ⊆ E) (H : Trace.WallDep E n D) :
    Trace.WallDep T n D := by
  intro j
  obtain ⟨p,hn,hd,hz⟩ := H j
  exact ⟨p,hn,hd,fun z h => hz z (he h)⟩

theorem fiber_mono {d : ℕ} {E E' : Finset L} (he : E' ⊆ E) (sx : L → A) (sy : L → B)
    (x : A → Pt d) (b : B) : fiber E' sx sy x b ⊆ fiber E sx sy x b := by
  apply image_subset_image
  exact filter_subset_filter _ he

private theorem realized_subset {t : ℕ} (p : A → Pt h) (F : Fin t → Poly h) (b : B) :
    Graph.realizedCodes (pass I p F) b ⊆
      ((fiber I.E I.src I.dst p b).filter fun z => eval z (∏ l, F l) ≠ 0).image
        (Partition.strictSignPattern F) := by
  intro s hs
  obtain ⟨e,he,hy,hc⟩ := (Graph.mem_realizedCodes _).mp hs
  change code F (p (I.src e)) = some s at hc
  obtain ⟨hn,hsig⟩ := (TraceCells.inSignCell_iff F s _).mp ((code_some F _ _).mp hc)
  exact mem_image.mpr ⟨p (I.src e),mem_filter.mpr ⟨mem_image.mpr
    ⟨e,mem_filter.mpr ⟨he,hy⟩,rfl⟩,hn⟩, hsig.symm⟩

/-- Format-only coefficient, with the normalizing `(2*h²+1)` in the degree. -/
def crossConst (d codim D : ℕ) : ℕ :=
  (Classical.choose (CutDeps.wall_codes d (d-codim) D)+1) * (2*d^2+1)^(d-codim)

theorem crossConst_pos (d codim D : ℕ) : 0 < crossConst d codim D := by
  unfold crossConst; positivity

private theorem realized_le {t δ c D : ℕ} (p : A → Pt h) (F : Fin t → Poly h) (b : B)
    (hF : (∏ l, F l).totalDegree ≤ 2 * h^2 * δ) (hδ : 1 ≤ δ)
    (ht : Trace.WallDep (fiber I.E I.src I.dst p b) (h-c) D) :
    (Graph.realizedCodes (pass I p F) b).card ≤ crossConst h c D * δ^(h-c) := by
  let E := fiber I.E I.src I.dst p b
  let T := E.filter fun z => eval z (∏ l, F l) ≠ 0
  have step := Classical.choose_spec (CutDeps.wall_codes h (h-c) D) t F T
    (dep_subset (filter_subset ..) ht) (fun z hz => (mem_filter.mp hz).2)
  have bound : (∏ l, F l).totalDegree + 1 ≤ (2*h^2+1)*δ := by
    rw [add_mul,one_mul];omega
  calc
    _ ≤ _ := card_le_card (realized_subset I p F b)
    _ ≤ _ := step
    _ ≤ (_+1) * (((2*h^2+1)*δ)^(h-c)) := Nat.mul_le_mul (Nat.le_succ _) (Nat.pow_le_pow_left bound _)
    _ = _ := by rw [crossConst,mul_pow,Nat.mul_assoc]

/-- One pass returns its whole zero-test, in addition to the graph bounds.
No nonvanishing is required of the finite sample. Dimension zero also works. -/
theorem single {c D : ℕ} (p : A → Pt h) (k : ℕ)
    (hw : ∀ b ∈ I.Y, Trace.WallDep (fiber I.E I.src I.dst p b) (h-c) D) :
    ∃ F : Fin (h*k) → Poly h, (∏ l, F l) ≠ 0 ∧ (∏ l, F l).totalDegree ≤ 2*h^2*2^k ∧
      Graph.RawBounds (pass I p F) (2^k) h c (crossConst h c D) := by
  obtain ⟨F, hn, hd, hc⟩ : ∃ F : Fin (h*k) → Poly h, (∏ l, F l) ≠ 0 ∧
      (∏ l, F l).totalDegree ≤ 2*h^2*2^k ∧ ∀ s : Signs (h*k),
        2^(h*k)*(I.X.filter fun z => HamCut.Partition.InSignCell F s (p z)).card ≤ 2*I.X.card ∧
        2^(h*k)*(I.E.filter fun e => HamCut.Partition.InSignCell F s (p (I.src e))).card ≤ 2*I.E.card := by
    rcases Nat.eq_zero_or_pos h with rfl | hpos
    · refine ⟨fun _ => 1, by simp, by simp, fun s => ?_⟩
      simp only [Nat.zero_mul, pow_zero, one_mul]
      exact ⟨(card_filter_le ..).trans (by omega), (card_filter_le ..).trans (by omega)⟩
    · exact exists_bi_sign_cut HamCut.sandwichOracle hpos I.X I.E p (p ∘ I.src) k
  refine ⟨F,hn,hd,Graph.RawBounds.of_mul (by positivity) ?_ ?_ ?_ ?_⟩
  · intro s _
    simpa only [← pow_mul, Nat.mul_comm k h, pass, Graph.edgeSet, code_some] using (hc s).2
  · intro s _
    simpa only [← pow_mul, Nat.mul_comm k h, pass, Graph.sourceSet, code_some] using (hc s).1
  · intro b hb
    exact_mod_cast realized_le I p F b hd Nat.one_le_two_pow (hw b hb)
  · change (univ : Finset (Fin (h*k) → Bool)).card ≤ _
    simp [← pow_mul,Nat.mul_comm k h]

/-- The exact first-pass wall. -/
@[simp] theorem mem_wall {t : ℕ} (p : A → Pt h) (F : Fin t → Poly h) (e : L) :
    e ∈ Graph.wallSet (pass I p F) ↔ e ∈ I.E ∧ eval (p (I.src e)) (∏ l, F l) = 0 := by
  simp only [Graph.mem_wallSet, pass,code_none]

/-- Uncut reverse instance for a fresh cut, on exactly the red-strict edges. -/
def reverseInstance {t : ℕ} (P : Graph.Pass A B L (Signs t)) (i : Signs t) : Instance B A L where
  X := Graph.crossSet P i
  Y := Graph.sourceSet P i
  E := Graph.edgeSet P i
  src := P.dst
  dst := P.src
  src_mem := fun _ he => (Graph.openEdge P he).2.2
  dst_mem := fun _ he => (Graph.openEdge P he).2.1

/-- The second graph codes are fresh polynomials on the other shore. -/
def geometry {t t' : ℕ} (P : Graph.Pass A B L (Signs t)) (q : B → Pt j)
    (F' : Signs t → Fin t' → Poly j) : Graph.TwoGeometry P (Signs t') where
  code i b := code (F' i) (q b)
  strict _ := univ
  complete := fun _ _ _ _ _ => mem_univ _

@[simp] theorem mem_second_wall {t t' : ℕ} (p : A → Pt h) (q : B → Pt j)
    (F : Fin t → Poly h) (F' : Signs t → Fin t' → Poly j) (i : Signs t) (e : L) :
    e ∈ Graph.wallSet ((geometry (pass I p F) q F').second i) ↔
      (e ∈ I.E ∧ HamCut.Partition.InSignCell F i (p (I.src e))) ∧ eval (q (I.dst e)) (∏ l, F' i l) = 0 := by
  simp only [Graph.mem_wallSet, Graph.TwoGeometry.second, geometry, Graph.reverseCell,
    Graph.mem_edgeSet, pass,code_none,code_some]

/-- Two independent endpoint masks with uniformly bounded wall equations. -/
theorem double {cx cy DX DY : ℕ} (p : A → Pt h) (q : B → Pt j) (k l : ℕ)
    (hx : ∀ b ∈ I.Y, Trace.WallDep (fiber I.E I.src I.dst p b) (h-cx) DX)
    (hy : ∀ a ∈ I.X, Trace.WallDep (fiber I.E I.dst I.src q a) (j-cy) DY) :
    ∃ (F : Fin (h*k) → Poly h) (F' : Signs (h*k) → Fin (j*l) → Poly j),
      (∏ t,F t) ≠ 0 ∧ (∏ t,F t).totalDegree ≤ 2*h^2*2^k ∧
      (∀ i, (∏ t,F' i t) ≠ 0 ∧ (∏ t,F' i t).totalDegree ≤ 2*j^2*2^l) ∧
      Graph.Plan (geometry (pass I p F) q F') (2^k) (2^l) h j cx cy
        (crossConst h cx DX) (crossConst j cy DY) := by
  obtain ⟨F,hn,hd,hraw⟩ := single I p k hx
  let P := pass I p F
  have cuts (i : Signs (h*k)) := single (reverseInstance P i) q l (c := cy) (D := DY) (fun a ha =>
    dep_subset (fiber_mono (Graph.edgeSet_subset P i) I.dst I.src q a)
      (hy a (Graph.sourceSet_subset P i ha)))
  choose F' hn' hd' hraw' using cuts
  exact ⟨F,F',hn,hd,fun i => ⟨hn' i,hd' i⟩,hraw,fun i _ => hraw' i⟩

end
end Polar24.Actual
