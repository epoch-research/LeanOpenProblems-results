import Submission.Row
import Submission.ER

/-! # An ordered graph forcing a monochromatic cone over a shift graph

An interval slot can point to any later key inside its interval. We first homogenize
these flags on increasing quadruples (source, left bound, target, right bound).
The keys for the ordered pairs `(i,j)` are in disjoint cells indexed by `i`, so
pointing at cell `j` induces precisely the shift edges. -/

namespace EZ595
namespace ConeConstruction

/-- In any coloring of the ordered pairs of a set too large to inject into `Set ℕ`,
some composable pair of increasing edges has the same color. -/
private theorem shift {I : Type} [LinearOrder I]
    (hbig : ∀ g : I → Set ℕ, ¬Function.Injective g) (f : I → I → ℕ) :
    ∃ i j k, i < j ∧ j < k ∧ f i j = f j k := by
  by_contra! h
  let g (i : I) : Set ℕ := {n | ∃ j, j < i ∧ f j i = n}
  have hd {i j : I} (hij : i < j) : g i ≠ g j := by
    intro he
    have hj : f i j ∈ g j := ⟨i, hij, rfl⟩
    rw [← he] at hj
    obtain ⟨k, hki, hk⟩ := hj
    exact h k i j hki hij hk
  exact hbig g (fun {i j} he ↦ le_antisymm (le_of_not_gt (fun h ↦ hd h he.symm))
    (le_of_not_gt (fun h ↦ hd h he)))

/-- Source of the apex, left bound of the apex, cell interiors, right bound of the apex. -/
private abbrev Layout (I : Type) := Fin 4 ×ₗ I ×ₗ Fin 3 ×ₗ I
private def code {I : Type} (k : Fin 4) (i : I) (t : Fin 3) (j : I) : Layout I :=
  toLex (k, toLex (i, toLex (t,j)))

private abbrev Birth (I : Type) := Fin 2 ×ₗ I ×ₗ I
private def born {I : Type} (t : Fin 2) (i j : I) : Birth I :=
  toLex (t, toLex (i,j))

private theorem cone_aux (C I : Type) [Nonempty C] [Inhabited I] [LinearOrder I] [WellFoundedLT I]
    (hbig : ∀ g : I → Set ℕ, ¬Function.Injective g) : Nonempty (Cone C) := by
  classical
  let apex : Layout I := code 0 default 0 default
  let lower : Layout I := code 1 default 0 default
  let upper : Layout I := code 3 default 0 default
  let l (i : I) : Layout I := code 2 i 0 default
  let r (i : I) : Layout I := code 2 i 2 default
  let p (i j : I) : Layout I := code 2 i 1 j
  have hap : apex < lower := by simp [apex, lower, code, Prod.Lex.toLex_lt_toLex]
  have hlo (i j : I) : lower < p i j := by simp [lower, p, code, Prod.Lex.toLex_lt_toLex]
  have hup (i j : I) : p i j < upper := by simp [upper, p, code, Prod.Lex.toLex_lt_toLex]
  have hl (i j : I) : l i < p i j := by simp [l, p, code, Prod.Lex.toLex_lt_toLex]
  have hr (i j : I) : p i j < r i := by simp [r, p, code, Prod.Lex.toLex_lt_toLex]
  have hsep {i j : I} (hij : i < j) : r i < l j := by
    simp [r, l, code, Prod.Lex.toLex_lt_toLex, hij, hij.ne]
  have hcell {i j k : I} (h1 : l i < p j k) (h2 : p j k < r i) : j = i := by
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim (lt_asymm ((hsep h).trans (hl j k)) h2)
    · exact h.symm
    · exact False.elim (lt_asymm ((hr j k).trans (hsep h)) h1)
  let A : Birth I := born 0 default default
  let B (i j : I) : Birth I := born 1 i j
  have hAB (i j : I) : A < B i j := by simp [A, B, born, Prod.Lex.toLex_lt_toLex]
  have hB {i j : I} (hij : i < j) (k : I) : B i j < B j k := by
    simp [B, born, Prod.Lex.toLex_lt_toLex, hij, hij.ne]
  obtain ⟨K, kNe, kOrd, kWell, hK⟩ := ER595.partition 4 C (Layout I)
  let leaf (s : K × K × K) (v : K) := s.1 < v ∧ s.2.1 < v ∧ v < s.2.2
  obtain ⟨R⟩ := row_exists K (K × K × K) C (Birth I) Prod.fst leaf
  have up {x y : R.V} (h : R.edge x y) : R.key x < R.key y := by
    rw [R.source h]
    exact (R.target h).1
  refine ⟨{ V := R.V, L := K, ordL := kOrd, ht := R.key, edge := R.edge,
            incr := up, get := ?_ }⟩
  intro c
  obtain ⟨f, hf⟩ := R.realize c
  let tab (q : Fin 4 → K) := f (q 0, q 1, q 3) (q 2)
  obtain ⟨e, he, d, hd⟩ := hK tab
  have mono {a b c' d' : Layout I} (hab : a < b) (hbc : b < c') (hcd : c' < d') :
      f (e a, e b, e d') (e c') = d := by
    let q : Fin 4 → Layout I := ![a,b,c',d']
    have hq : StrictMono q := Fin.strictMono_iff_lt_succ.mpr (fun i ↦ by
      fin_cases i <;> first | exact hab | exact hbc | exact hcd)
    exact hd q hq
  let t (n : Birth I) : K × K × K :=
    let i := (ofLex (ofLex n).2).1
    let j := (ofLex (ofLex n).2).2
    if (ofLex n).1 = 0 then (e apex, e lower, e upper) else (e (p i j), e (l j), e (r j))
  have tA : t A = (e apex, e lower, e upper) := by simp [t, A, born]
  have tB (i j : I) : t (B i j) = (e (p i j), e (l j), e (r j)) := by simp [t, B, born]
  obtain ⟨v, hv, hpair⟩ := hf t
  let z (i j : I) := v (B i j)
  have hk (i j : I) : R.key (z i j) = e (p i j) := by
    change R.key (v (B i j)) = _
    rw [hv, tB]
  have apex_edge (i j : I) : R.edge (v A) (z i j) ∧ c (v A) (z i j) = d := by
    obtain ⟨ha, hc⟩ := hpair A (B i j) (hAB i j)
    rw [tA, tB] at ha hc
    refine ⟨ha.mpr ⟨he (hap.trans (hlo i j)), he (hlo i j), he (hup i j)⟩, ?_⟩
    exact hc.trans (mono hap (hlo i j) (hup i j))
  have shift_edge {i j : I} (hij : i < j) (k : I) :
      R.edge (z i j) (z j k) ∧ c (z i j) (z j k) = d := by
    obtain ⟨ha, hc⟩ := hpair (B i j) (B j k) (hB hij k)
    rw [tB, tB] at ha hc
    have hpl := (hr i j).trans (hsep hij)
    refine ⟨ha.mpr ⟨he (hpl.trans (hl j k)), he (hl j k), he (hr j k)⟩, ?_⟩
    exact hc.trans (mono hpl (hl j k) (hr j k))
  have key_link {i j g k : I} (hi : i < j) (hx : R.edge (z i j) (z g k)) : g = j := by
    have hxy := up hx
    rw [hk, hk, he.lt_iff_lt] at hxy
    have hbirth : B i j < B g k := by
      simpa [B, born, p, code, Prod.Lex.toLex_lt_toLex] using hxy
    have hh := ((hpair _ _ hbirth).1).mp hx
    rw [tB, tB] at hh
    exact hcell (he.lt_iff_lt.mp hh.2.1) (he.lt_iff_lt.mp hh.2.2)
  let Y := { w : R.V | ∃ i j : I, i < j ∧ w = z i j }
  refine ⟨v A, Y, d, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨i,j,_,rfl⟩
    exact apex_edge i j
  · rintro _ ⟨i,j,hij,rfl⟩ _ ⟨g,k,_,rfl⟩ h
    obtain rfl := key_link hij h
    exact (shift_edge hij k).2
  · rintro _ ⟨i,j,hij,rfl⟩ _ ⟨g,k,hgk,rfl⟩ _ ⟨a,b,_,rfl⟩ h1 h2 h3
    exact hgk.ne (by trans a; exact (key_link hij h1).trans (key_link hij h3).symm; exact key_link hgk h2)
  · intro color
    obtain ⟨i,j,k,hij,hjk,hh⟩ := shift hbig (fun i j ↦ color (z i j))
    exact ⟨z i j, ⟨i,j,hij,rfl⟩, z j k, ⟨j,k,hjk,rfl⟩, (shift_edge hij k).1, hh⟩

end ConeConstruction

theorem cone_exists (C : Type) [Nonempty C] : Nonempty (Cone C) := by
  classical
  let I := Set (Set ℕ)
  obtain ⟨ordI, wfI⟩ := exists_wellFoundedLT I
  exact ConeConstruction.cone_aux C I (fun _ ↦ Function.cantor_injective _)

end EZ595
