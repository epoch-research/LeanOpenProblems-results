import Submission.LowerDensity
import Submission.LowerElim

namespace Erdos571.Aux
open Function Finset Fintype SimpleGraph MvPolynomial Matrix
open scoped BigOperators Classical
noncomputable section

/-- Vertices in a `Z`-fold rooted blowup: `R` are the roots, `A` the interior. -/
abbrev Vtx (R A Z : Type) := R ⊕ Z × A

def incl {R A Z : Type} (z : Z) : R ⊕ A ↪ Vtx R A Z :=
  (Function.Embedding.refl R).sumMap ⟨fun a => (z,a), fun _ _ h => (Prod.mk.inj h).2⟩

lemma incl_r {R A Z : Type} (z : Z) (a : A) : incl (R := R) z (Sum.inr a) = Sum.inr (z,a) := rfl
lemma incl_l {R A Z : Type} (z : Z) (r : R) : incl (A := A) z (Sum.inl r) = Sum.inl r := rfl

/-- A simple rooted pattern, with an arbitrary orientation and enumeration of its edges.
Roots form an independent set. -/
structure Pattern (R A B : Type) where
  l : B → R ⊕ A
  r : B → R ⊕ A
  edges_inj : Injective (fun i => s(l i,r i))
  loopless : ∀ i, l i ≠ r i
  touches : ∀ i, (∃ a, l i = Sum.inr a) ∨ ∃ a, r i = Sum.inr a

namespace Pattern
variable {R A B Z : Type}

def piece (T : Pattern R A B) (i : Z × B) : Sym2 (Vtx R A Z) :=
  s(incl i.1 (T.l i.2), incl i.1 (T.r i.2))

lemma piece_injective (T : Pattern R A B) : Injective (T.piece (Z := Z)) := by
  rintro ⟨z,i⟩ ⟨z',j⟩ (h : s(incl z (T.l i), incl z (T.r i)) = s(incl z' (T.l j), incl z' (T.r j)))
  let f : Vtx R A Z → R ⊕ A := Sum.map id Prod.snd
  have hf (k : Z) (v : R ⊕ A) : f (incl k v) = v := by cases v <;> rfl
  have hij := congrArg (Sym2.map f) h
  simp only [Sym2.map_mk, hf] at hij
  have := T.edges_inj hij; subst j
  have he {a : A} {v : R ⊕ A} (hh : incl z (Sum.inr a) = incl z' v) : z = z' := by
    cases v with
    | inl r => cases hh
    | inr a' => exact (Prod.mk.inj (Sum.inr.inj hh)).1
  suffices z = z' by simp [this]
  rcases T.touches i with ⟨a,ha⟩|⟨a,ha⟩ <;> rw [ha] at h <;>
    rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> first | exact he h₁ | exact he h₂

/-- The union of `Z` labelled disjoint-interior copies. -/
def blow (T : Pattern R A B) (Z : Type) : SimpleGraph (Vtx R A Z) :=
  fromEdgeSet (Set.range (T.piece (Z := Z)))

lemma blow_adj (T : Pattern R A B) (z : Z) (i : B) :
    (T.blow Z).Adj (incl z (T.l i)) (incl z (T.r i)) :=
  ⟨⟨(z,i),rfl⟩,(incl z).injective.ne (T.loopless i)⟩

end Pattern

abbrev Host (B K : Type) := Bool × (B → K)
abbrev Lab (B : Type) := Bool × B

def label {B K : Type} (u v : Host B K) : Lab B → K := fun i => if i.1 = u.1 then u.2 i.2 else v.2 i.2

lemma label_comm {B K : Type} {u v : Host B K} (h : u.1 ≠ v.1) : label u v = label v u := by
  obtain ⟨bu,u⟩ := u; obtain ⟨bv,v⟩ := v
  funext ⟨b,j⟩; cases bu <;> cases bv <;> cases b <;> simp_all [label]

def pairEdge {B K : Type} (x : Lab B → K) : Sym2 (Host B K) :=
  s((false,fun j => x (false,j)),(true,fun j => x (true,j)))

lemma pairEdge_inj {B K : Type} : Injective (pairEdge (B := B) (K := K)) := by
  intro x y H
  rw [pairEdge, pairEdge, Sym2.eq_iff] at H
  simp only [Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, false_and, true_and,
    and_self, or_false] at H
  funext ⟨b,j⟩; cases b <;> first | exact congrFun H.1 j | exact congrFun H.2 j

lemma pairEdge_label {B K : Type} {u v : Host B K} (h : u.1 ≠ v.1) : pairEdge (label u v) = s(u,v) := by
  obtain ⟨bu,u⟩ := u; obtain ⟨bv,v⟩ := v
  cases bu <;> cases bv <;> first | contradiction | simp [pairEdge, label]

variable {A B I K : Type} [Fintype I] [DecidableEq I] [Fintype B] [Field K]

def host (c : Coeff A I (Lab B) K) : SimpleGraph (Host B K) where
  Adj u v := u.1 ≠ v.1 ∧ passes c (label u v)
  symm := ⟨fun _ _ h => ⟨h.1.symm, label_comm h.1 ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma host_lower [Fintype K] [DecidableEq B] (c : Coeff A I (Lab B) K) :
    #{x : Lab B → K | passes c x} ≤ (host c).edgeFinset.card := by
  apply Finset.card_le_card_of_injOn pairEdge _ pairEdge_inj.injOn
  intro x hx
  rw [mem_coe, mem_filter_univ] at hx
  change pairEdge x ∈ (host c).edgeFinset
  rw [SimpleGraph.mem_edgeFinset, pairEdge, SimpleGraph.mem_edgeSet]
  refine ⟨Bool.false_ne_true, ?_⟩
  convert hx using 2
  funext ⟨b,j⟩; cases b <;> rfl

namespace Pattern
variable {R A B Z F : Type} [Fintype R] [Fintype A] [Fintype B] [Fintype Z]
  [DecidableEq B] [DecidableEq Z] [Field F]

/-- One feature-packing imposes a nontrivial polynomial relation on parameters and coordinates of a petal vertex. -/
lemma obstruction (T : Pattern R A B) (a0 : A) (b0 : B)
    (hsize : card R * card B + 1 < card Z) :
    ∃ L : MvPolynomial ((A × Feat (Z × B) (Lab B)) ⊕ Z) F, L ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra F K] (c : Coeff A (Z × B) (Lab B) K)
        (φ : Vtx R A Z ↪ Host B K),
        (∀ z b, (host c).Adj (φ (incl z (T.l b))) (φ (incl z (T.r b)))) →
        aeval (Sum.elim c (fun z => (φ (.inr (z,a0))).2 b0)) L = 0 := by
  classical
  let I := Z × B
  let M := Feat I (Lab B)
  let V := (Vtx R A Z) × B
  let varAt (o : I → Bool) (i : I) (j : Lab B) : V :=
    (incl i.1 (if j.1 = o i then T.l i.2 else T.r i.2), j.2)
  let P (o : I → Bool) : Matrix I M (MvPolynomial V F) :=
    fun i => features (fun j => X (varAt o i j))
  let Q (z : Z) : MvPolynomial V F := X (.inr (z,a0), b0)
  have hm : card I ≤ card M := by
    let f (i : I) : M := fun j => if i = j then some (false,b0) else none
    apply Fintype.card_le_of_injective f
    intro i j h
    by_contra hne
    have h' := congrFun h i; simp [f, Ne.symm hne] at h'
  have hdim : card V + card A * (card M - card I) + 1 < card A * card M + card Z := by
    have hc : card A * (card M - card I) + card A * card I = card A * card M := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hm]
    simp only [I, Vtx, V, Fintype.card_prod, Fintype.card_sum] at hc ⊢
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm (card Z) (card A) (card B)]
    omega
  choose L hL h0 using fun o => PolynomialLower.incidence_elim (P o) Q hdim
  refine ⟨∏ o, L o, prod_ne_zero_iff.mpr (fun o _ => hL o), ?_⟩
  intro K _ _ c φ hadj
  let v (w : V) := (φ w.1).2 w.2
  let o (i : I) := (φ (incl i.1 (T.l i.2))).1
  let y (i : I) := label (φ (incl i.1 (T.l i.2))) (φ (incl i.1 (T.r i.2)))
  have hy : Injective y := by
    have he (i : I) : pairEdge (y i) = (Sym2.map φ) (T.piece i) := pairEdge_label (hadj i.1 i.2).1
    intro i j hij
    exact T.piece_injective (Sym2.map.injective φ.injective ((he i).symm.trans ((congrArg pairEdge hij).trans (he j))))
  have hx (i : I) (j : Lab B) : v (varAt o i j) = y i j := by
    simp [v,varAt,y,label,o]; split_ifs <;> rfl
  have hev (i : I) (m : M) : aeval v (P o i m) = features (y i) m := by
    simp only [P, features, map_prod]
    apply Finset.prod_congr rfl; intro j _; cases h : m j <;> simp [obs, hx]
  have hc (a i) : ∑ m : M, aeval v (P o i m) * c (a,m) = 0 := by
    simp_rw [hev]; exact (hadj i.1 i.2).2 a
  obtain ⟨g,hg⟩ := exists_pivot (features_surj y hy (Function.Embedding.refl I))
  have H := h0 o K v c hc ⟨g, by
    simp only [hev]
    convert! hg using 1⟩
  rw [map_prod]; apply Finset.prod_eq_zero (mem_univ o)
  simpa [Q,v] using H

/-- A single proper polynomial locus contains all parameters admitting sufficiently
large blowups. -/
lemma avoids (T : Pattern R A B) (a0 : A) (hsize : card R * card B + 1 < card Z) :
    ∃ P : MvPolynomial (A × Feat (Z × B) (Lab B)) F, ∃ s : ℕ, P ≠ 0 ∧
      ∀ (K : Type) [Field K] [Algebra F K] (c : Coeff A (Z × B) (Lab B) K), aeval c P ≠ 0 →
        ∀ n ≥ s, (T.blow (Fin n)).Free (host c) := by
  classical
  choose L hL h0 using fun b => T.obstruction (F := F) a0 b hsize
  choose P m hP hm using fun b => PolynomialLower.exceptional_grid (L b) (hL b)
  refine ⟨∏ b, P b, 2 * (∏ b, m b) + 1, prod_ne_zero_iff.mpr (fun b _ => hP b), ?_⟩
  intro K _ _ c hc n hn ⟨copy⟩
  rw [map_prod, prod_ne_zero_iff] at hc
  let wt (u : Fin n) := copy (Sum.inr (u,a0))
  let vals (b : B) := Finset.univ.image (fun u : Fin n => (wt u).2 b)
  have hmem (b u) : (wt u).2 b ∈ vals b := mem_image_of_mem _ (mem_univ _)
  have wInj : Injective wt := fun _ _ hxy => (Prod.mk.inj (Sum.inr.inj (copy.injective hxy))).1
  let pack (u : Fin n) : Bool × ((b : B) → ↥(vals b)) := ((wt u).1,fun b => ⟨_,hmem b u⟩)
  have hcount := Fintype.card_le_of_injective pack (by
    intro u v h
    apply wInj; exact Prod.ext (congrArg (fun x : Bool × ((b : B) → ↥(vals b)) => x.1) h) (funext (fun b => congrArg (fun x : Bool × ((b : B) → ↥(vals b)) => (x.2 b).val) h)))
  have hex : ∃ b, m b ≤ (vals b).card := by
    by_contra! h
    have H := Finset.prod_le_prod' (s := univ) (fun b _ => (h b).le)
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool, Fintype.card_pi, Fintype.card_coe] at hcount
    omega
  obtain ⟨b,hb⟩ := hex
  obtain ⟨z,hz,hne⟩ := hm b K c (hc b (mem_univ _)) (vals b) hb
  have hf (i : Z) : ∃ u : Fin n, (wt u).2 b = z i := by simpa [vals] using hz i
  choose t ht using hf
  let g : Z ↪ Fin n := ⟨t, fun i j hij => z.injective <| (ht i).symm.trans ((congrArg (fun u => (wt u).2 b) hij).trans (ht j))⟩
  let f0 : Vtx R A Z ↪ Vtx R A (Fin n) := (Function.Embedding.refl R).sumMap (g.prodMap (.refl A))
  let φ := f0.trans (⟨copy,copy.injective⟩ : Vtx R A (Fin n) ↪ Host B K)
  have hφ (i : Z) (d : B) : (host c).Adj (φ (incl i (T.l d))) (φ (incl i (T.r d))) := by
    have hh (w : R ⊕ A) : f0 (incl i w) = incl (g i) w := by cases w <;> rfl
    exact copy.toHom.map_adj (by change (T.blow (Fin n)).Adj (f0 _) (f0 _); rw [hh,hh]; exact T.blow_adj _ _)
  apply hne
  convert! h0 b K c φ hφ using 2
  congr 1
  funext v
  cases v with
  | inl j => rfl
  | inr i => exact (ht i).symm

end Pattern
end
end Erdos571.Aux
