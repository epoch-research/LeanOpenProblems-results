import Submission.Escape

/-!
# Lower bounds for a graph containing many dense patches

A patch adds `a` vertices over at most `r` common roots and supplies `b` edges.
The algebraic graph avoids any sufficiently large collection of distinct patches
supplying disjoint edge sets. This includes the disjoint powers of rooted trees.
-/

namespace Erdos571.Generic
noncomputable section
open Filter Set Function SimpleGraph Finset
open scoped BigOperators SimpleGraph

/-- A collection of patches on specified vertices. The list of edges can have completely different
shapes on the different patches. Only the numbers of vertices and of distinct edges matter. -/
structure Patchwork {V : Type} (G : SimpleGraph V) (P : Type) (a b r : ℕ) where
  root : Fin r → V
  petal : P → Fin a → V
  petal_inj : Injective petal
  fst : P × Fin b → Fin r ⊕ Fin a
  snd : P × Fin b → Fin r ⊕ Fin a
  edge : ∀ z, G.Adj (Sum.elim root (petal z.1) (fst z)) (Sum.elim root (petal z.1) (snd z))
  edge_inj : Injective fun z => s(Sum.elim root (petal z.1) (fst z), Sum.elim root (petal z.1) (snd z))

abbrev Vect (b : ℕ) (K : Type) := Fin b → K

section Poly
variable {a h m L : ℕ} {K : Type} [Field K]
local notation "b" => (h+a)
local notation "D" => (b+h)

def src (u : Vect D K) : Vect b K := fun j => u (Fin.castAdd h j)
def tgt (c : Par a m L → K) (u : Vect D K) : Vect b K :=
  Fin.append (fun j => u (Fin.natAdd b j)) (out c u)

def polyGraph (c : Par a m L → K) : SimpleGraph (Vect b K) :=
  fromRel (fun x y => ∃ u : Vect D K, src u = x ∧ tgt c u = y)

lemma polyAdj {c : Par a m L → K} {v w : Vect b K} (hu : (polyGraph c).Adj v w) :
    ∃ u, s(src u, tgt c u) = s(v,w) := by
  rcases hu.2 with ⟨u,rfl,rfl⟩|⟨u,rfl,rfl⟩
  · exact ⟨u,rfl⟩
  · exact ⟨u,Sym2.eq_swap⟩

open scoped Classical in
lemma polyGraph_count [Fintype K] (c : Par a m L → K) (hh : 0 < h) :
    Fintype.card K ^ D ≤ 4 * #(polyGraph (h := h) c).edgeFinset := by
  classical
  let G := polyGraph (h := h) c
  let endp (u : Vect D K) := (src u, tgt c u)
  let dec (d : Vect b K × Vect b K) : Vect D K := Fin.append d.1 fun j => d.2 (Fin.castAdd a j)
  have hdec : LeftInverse dec endp := fun u => by simp only [endp, dec, tgt, Fin.append_left]; exact (Fin.append_castAdd_natAdd (m := b) (n := h) (f := u))
  let f (u : Vect D K) : Vect b K ⊕ G.Dart :=
    if he : (endp u).1 = (endp u).2 then .inl (src u) else
    .inr ⟨endp u, he, Or.inl ⟨u,rfl,rfl⟩⟩
  let g : Vect b K ⊕ G.Dart → Vect D K := Sum.elim (fun v => dec (v,v)) (fun d => dec d.toProd)
  have hgf : LeftInverse g f := by
    intro u
    dsimp [f]
    split_ifs with he
    · change dec (src u, src u) = u
      rw [show (src u, src u) = endp u from Prod.ext rfl he, hdec]
    · exact hdec u
  have hc := Fintype.card_le_of_injective f hgf.injective
  simp only [Vect, Fintype.card_fun, Fintype.card_fin, Fintype.card_sum, G.dart_card_eq_twice_card_edges] at hc
  have hq : 2 ≤ Fintype.card K ^ h := by
    exact (Nat.succ_le_of_lt Fintype.one_lt_card).trans <| by simpa using (Nat.pow_le_pow_right (Nat.zero_lt_of_lt Fintype.one_lt_card) hh : Fintype.card K ^ 1 ≤ _)
  change Fintype.card K ^ D ≤ 4*#G.edgeFinset
  nlinarith [pow_add (Fintype.card K) b h, Nat.mul_le_mul_left (Fintype.card K ^ b) hq]

lemma patchwork_to_patches {V P : Type} {H : SimpleGraph V} {r : ℕ} (T : Patchwork H P a b r)
    {c : Par a m L → K} (f : H.Copy (polyGraph (h := h) c)) :
    Patches (P := P) b r (out (d := D) c) := by
  classical
  let vert (p : P) := Sum.elim T.root (T.petal p)
  let w (i : Fin r × Fin b) := f (T.root i.1) i.2
  let x (p : P) (j : Fin a × Fin b) := f (T.petal p j.1) j.2
  have hX : Injective x := fun p q hpq => T.petal_inj (funext fun v => f.injective (funext fun j => congrFun hpq (v,j)))
  have hev (z : P × Fin b) : ∃ u, s(src u,tgt c u) = s(f (vert z.1 (T.fst z)), f (vert z.1 (T.snd z))) :=
    polyAdj (f.toHom.map_adj (T.edge z))
  choose u hu using hev
  have hU : Injective u := by
    intro z z' h
    apply T.edge_inj
    apply f.toEmbedding.sym2Map.injective
    exact (hu z).symm.trans (h ▸ hu z')
  have hh (p : P) (q : Fin r ⊕ Fin a) (j : Fin b) : f (vert p q) j ∈ range (Sum.elim w (x p)) := by
    rcases q with q|q
    · exact ⟨.inl (q,j),rfl⟩
    · exact ⟨.inr (q,j),rfl⟩
  have hs (z : P × Fin b) (j : Fin b) : src (u z) j ∈ range (Sum.elim w (x z.1)) ∧ tgt c (u z) j ∈ range (Sum.elim w (x z.1)) := by
    rcases Sym2.eq_iff.mp (hu z) with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rw [h1,h2] <;> exact ⟨hh _ _ _, hh _ _ _⟩
  refine ⟨w,x,u,hX,hU,fun z j => ?_, fun z i => ?_⟩
  · induction j using Fin.addCases with
    | left j => exact (hs z j).1
    | right j => simpa [tgt] using (hs z (Fin.castAdd a j)).2
  · simpa [tgt] using (hs z (Fin.natAdd h i)).2

end Poly

lemma free_map_of_card {V W A : Type} [Fintype A] [Fintype V] {G : SimpleGraph V} {H : SimpleGraph A}
    (hHG : H.Free G) (e : V ↪ W) (hc : Fintype.card A ≤ Fintype.card V) : H.Free (G.map e) := by
  classical
  rintro ⟨φ⟩
  let t := {u : A | φ u ∈ range e}
  let g (u : t) := u.2.choose
  have hg (u : t) : e (g u) = φ u := u.2.choose_spec
  have hgi : Injective g := fun u v h => Subtype.ext (φ.injective ((hg u).symm.trans ((congrArg e h).trans (hg v))))
  let φ₀ := (Function.Embedding.nonempty_of_card_le hc).some
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (fun u : t => φ₀ u.1) g (φ₀.injective.comp Subtype.val_injective) hgi
  refine hHG ⟨⟨⟨σ ∘ φ₀, fun {u v} huv => ?_⟩, σ.injective.comp φ₀.injective⟩⟩
  obtain ⟨i,j,hij,hi,hj⟩ := (map_adj e _ _ _).1 <| φ.toHom.map_adj huv
  have ui : u ∈ t := ⟨i,hi⟩
  have vj : v ∈ t := ⟨j,hj⟩
  change G.Adj (σ (φ₀ u)) (σ (φ₀ v))
  rwa [hσ ⟨u,ui⟩, hσ ⟨v,vj⟩, e.injective ((hg ⟨u,ui⟩).trans hi.symm), e.injective ((hg ⟨v,vj⟩).trans hj.symm)]

open Asymptotics

/-- A general rooted-patch lower bound. A graph admitting the patchwork (the disjoint power of
a rooted `b`-edge graph with `a` nonroots and no root-root edges, for instance) has extremal
number at least a constant times `n^(2-a/b)`. -/
theorem patchwork_lower (a b r : ℕ) (hab : a < b) :
    ∃ p : ℕ, ∀ {A : Type} [Fintype A] {H : SimpleGraph A},
    Patchwork H (Pre p) a b r →
      IsBigO atTop (fun n : ℕ => (n : ℝ) ^ (2 - (a : ℝ) / b))
        (fun n : ℕ => (extremalNumber n H : ℝ)) := by
  classical
  obtain ⟨h,rfl⟩ : ∃ h, b = h+a := ⟨b-a,by omega⟩
  have hh : 0 < h := by omega
  let b := h+a
  let d := b+h
  obtain ⟨p,hp⟩ := exists_finite_escape a b r d
  refine ⟨p, fun {A} _ {H} ph => ?_⟩
  obtain ⟨t,ht⟩ := eventually_atTop.mp hp
  let B : ℕ := 2^b
  have hb : 0 < b := by dsimp [b]; omega
  have hB : 1 < B := Nat.one_lt_pow hb.ne' (by decide)
  let α : ℝ := 2 - (a : ℝ) / b
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  have hal : (b:ℝ) * α = d := by dsimp [α,b,d]; push_cast; field_simp; ring
  have hα : 0 ≤ α := by nlinarith [show 0 ≤ (d:ℝ) from by positivity]
  refine IsBigO.of_bound ((B:ℝ)^α*4) ?_
  filter_upwards [eventually_ge_atTop (B ^ (max t (Fintype.card A)+1))] with n hn
  have hn0 : n ≠ 0 := (lt_of_lt_of_le (pow_pos (Nat.zero_lt_of_lt hB) _) hn).ne'
  have hlog : max t (Fintype.card A)+1 ≤ Nat.log B n := (Nat.le_log_iff_pow_le hB hn0).2 hn
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.log B n ≠ 0 by omega)
  change Nat.log B n = i+1 at hi
  have hhlog : max t (Fintype.card A)+1 ≤ i+1 := by omega
  obtain ⟨c,hno⟩ := ht i (by omega)
  let K := GaloisField 2 (i+1)
  let _ := Fintype.ofFinite K
  let q := 2^(i+1)
  have hK : Fintype.card K = q := by rw [← Nat.card_eq_fintype_card, GaloisField.card _ _ (by omega)]
  let V := Vect b K
  let G : SimpleGraph V := polyGraph (h := h) c
  have hV : Fintype.card V = q^b := by simp [V,Vect,hK]
  have hqb : q^b = B^(i+1) := by dsimp [q,B]; rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have hVn : Fintype.card V ≤ n := by rw [hV,hqb, ← hi]; exact Nat.pow_log_le_self _ hn0
  have hn' : n ≤ B*(q^b) := by
    rw [hqb,← pow_succ',← hi]; exact (Nat.lt_pow_succ_log_self hB n).le
  have hag : Fintype.card A ≤ Fintype.card V := by
    rw [hV,hqb]
    exact (show Fintype.card A ≤ i+1 by omega).trans (Nat.lt_pow_self hB).le
  have hG : H.Free G := fun ⟨f⟩ => hno (patchwork_to_patches ph f)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (β := Fin n) (by simpa using hVn)
  have hE : #G.edgeFinset ≤ extremalNumber n H := by
    convert card_edgeFinset_le_extremalNumber (free_map_of_card hG e hag) using 1
    · symm; exact G.card_edgeFinset_map e
    · simp
  have hcnt : q^d ≤ 4*extremalNumber n H := by
    apply le_trans _ (Nat.mul_le_mul_left 4 hE)
    rw [←hK]
    exact polyGraph_count (K := K) c hh
  have hnr : (n:ℝ) ≤ (B:ℝ) * (q:ℝ)^b := by exact_mod_cast hn'
  have hqb' : ((q:ℝ)^b)^α = (q:ℝ)^d := by
    rw [← Real.rpow_natCast_mul (by positivity : (0:ℝ) ≤ q), hal, Real.rpow_natCast]
  have := calc
    (n:ℝ)^α ≤ ((B:ℝ) * (q:ℝ)^b)^α := Real.rpow_le_rpow (by positivity) hnr hα
    _ = (B:ℝ)^α * (q:ℝ)^d := by rw [Real.mul_rpow (by positivity) (by positivity), hqb']
    _ ≤ (B:ℝ)^α * (4*extremalNumber n H) := by gcongr; exact_mod_cast hcnt
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (extremalNumber n H)), mul_assoc] using this

end
end Erdos571.Generic
