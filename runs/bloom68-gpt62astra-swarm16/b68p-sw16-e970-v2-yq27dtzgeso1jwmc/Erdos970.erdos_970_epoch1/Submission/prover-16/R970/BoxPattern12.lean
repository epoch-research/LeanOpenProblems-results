import Submission.R970.BoxKeys12

/-! # A genuine p12 forced pair block gives a mark on the complete word
No accumulated rounding of the state is necessary. Only the slot scale of the
actual occurrence witnesses the purely structural existential test. -/
namespace MarkedBox12
open Finset Real Forced12 LowerFlow12 Flow6
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000

lemma idx_mono_prime {η : ℝ} (hη : 0 < η) {p q : ℕ} (hp : p.Prime) (hpq : p ≤ q) : idx η p ≤ idx η q :=
  Nat.floor_mono (div_le_div_of_nonneg_right (log_le_log (Nat.cast_pos.mpr hp.pos) (by exact_mod_cast hpq)) hη.le)

lemma prime_lt_of_key_lt {η : ℝ} (hη : 0 < η) {p q : ℕ} (hq : q.Prime) (h : idx η p < idx η q) : p<q := by
  by_contra! hh; exact h.not_ge (idx_mono_prime hη hq hh)

/-- Flatten chronological pair transitions without losing the position of any slot. -/
lemma rect_flat {F : ℕ → Finset ℕ} {w : List Pair} {n i : ℕ} (hw : w ∈ rect F n i) :
    (Pairs.primes w).length = 2*n ∧
    ∀ k (hk : k < (Pairs.primes w).length), (Pairs.primes w)[k] ∈ F (i+k) := by
  induction n generalizing w i with
  | zero => simp only [rect,mem_singleton] at hw; subst w; simp [Pairs.primes]
  | succ n ih =>
    cases w with
    | nil => simp [rect] at hw
    | cons e w =>
      obtain ⟨p,q⟩ := e
      obtain ⟨⟨hp,hq⟩,ht⟩ := (show (p ∈ F i ∧ q ∈ F (i+1)) ∧ w ∈ rect F n (i+2) by
        simpa only [rect,cons_mem_consUnion,mem_product] using hw)
      obtain ⟨hl,ha⟩ := ih ht
      refine ⟨by simp [Pairs.primes,hl]; omega,?_⟩
      intro k hk; cases k with
      | zero => simpa [Pairs.primes] using hp
      | succ k => cases k with
        | zero => exact hq
        | succ k => simpa only [Pairs.primes,List.getElem_cons_succ,show i+(k+1+1)=i+2+k by omega] using (ha k (by simpa [Pairs.primes] using hk))

/-- Splice a p12 pattern into ANY finished ordered prime prefix (in particular after
extending the original marked prefix by arbitrary ordered steering pairs). The only
extra left-edge check is the bound on ACTUAL preceding logs, which regularity gives. -/
theorem forced_at {s : ℕ} (hs : Odd s) {η Y lo hi : ℝ} (hη : 0<η) (hy : 0<Y)
    (hlo : lo≤Y) (hhi : Y≤hi) {w : List Pair} (hw : w∈pattern s η Y)
    (a c : List ℕ) (hprior : ∀ p∈a, p.Prime ∧ 3*ell p ≤ Y)
    (hsort : (a++(Pairs.primes w++c)).Pairwise (· < ·)) :
    At s η lo hi (ids η (a++(Pairs.primes w++c))) a.length := by
  let v := Pairs.primes w
  let u := v.take (s+1)
  obtain ⟨hlen,haxes⟩ := rect_flat (show w∈rect (axis s η Y) (steps s) 0 from hw)
  change v.length=2*steps s at hlen; rw [twice_steps hs] at hlen
  change ∀ k (h : k < v.length), v[k] ∈ axis s η Y (0+k) at haxes; simp only [zero_add] at haxes
  have hlenU : u.length=s+1 := List.length_take_of_le (by omega)
  have htail : (v.drop (s+1)).length=2 := by simp [hlen]
  obtain ⟨g,h,t,he⟩ : ∃ g h : ℕ, ∃ t : List ℕ, v.drop (s+1)=g::h::t := by
    obtain ⟨g,l,e⟩ := List.exists_cons_of_length_pos (show 0<(v.drop (s+1)).length by omega)
    rw [e,List.length_cons] at htail
    obtain ⟨h,t,rfl⟩ := List.exists_cons_of_length_pos (show 0<l.length by omega)
    exact ⟨_,_,_,e⟩
  have ht : t = [] := by simpa [he] using htail
  subst t
  have hu : v=u++[g,h] := by rw [← he]; exact (List.take_append_drop ..).symm
  have hslot {i p : ℕ} (hh : p ∈ axis s η Y i) : Slot s η Y i (idx η p) := ((mem_pool hη).mp hh).2
  have hau (i) (hlt : i<u.length) : u[i] ∈ axis s η Y i := by
    have hv := haxes i (by omega)
    simpa only [u,List.getElem_take] using hv
  have heg : v[s+1]'(by omega) = g := by simp only [hu,← hlenU,List.getElem_append_right (le_refl _),Nat.sub_self,List.getElem_cons_zero]
  have heh : v[s+2]'(by omega) = h := by
    have hh : u.length ≤ s+2 := by omega
    simp only [hu,List.getElem_append_right hh,show s+2-u.length=1 by omega,List.getElem_cons_succ,List.getElem_cons_zero]
  have hag : g ∈ axis s η Y (s+1) := heg ▸ haxes (s+1) (by omega)
  have hah : h ∈ axis s η Y (s+2) := heh ▸ haxes (s+2) (by omega)
  have hg0 := (axis_log hη hag).1
  let j := ids η u
  let z := [g,h]++c
  have hsg : ∀ r∈z, idx η g ≤ idx η r := by
    have horder := (List.pairwise_append.mp hsort).2.1
    change (v++c).Pairwise _ at horder; rw [hu,List.append_assoc] at horder
    have hall := (List.pairwise_cons.mp (List.pairwise_append.mp horder).2.1).1
    intro r hr; rcases List.mem_cons.mp (show r∈g::h::c from hr) with rfl|hm
    · rfl
    · exact idx_mono_prime hη hg0 (hall r hm).le
  refine ⟨ids η a,j,ids η z,?_,by simp [ids],?_,?_,?_,?_,?_⟩
  · change ids η (a++(v++c)) = _; rw [hu]; simp [j,z,ids,List.append_assoc]
  · simpa [j,ids] using hlenU
  · apply List.pairwise_iff_getElem.mpr
    intro i k hi' hk' hik
    have h1 : i<u.length := by simpa [j,ids] using hi'
    have h2 : k<u.length := by simpa [j,ids] using hk'
    simp only [j,ids,List.getElem_map]
    exact (axis_cell_gap hy hη hik (by omega) (hau i h1) (hau k h2)).2
  · intro r hr k hk
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hk
    obtain ⟨i,hi',rfl⟩ := List.getElem_of_mem hq
    obtain ⟨hprime,hsmall⟩ := hprior p hp
    have hlow := ((mem_pool hη).mp (hau i hi')).2.2.1
    have hspan := mul_le_mul_of_nonneg_right (span (s:=s) (i:=i) (by omega)).1 hy.le
    have hl := (idx_bounds hη hprime).1
    have hstrict : left η (idx η p) < left η (idx η u[i]) := by linarith only [hsmall,hl,hspan,hlow,hy]
    have := (mul_lt_mul_iff_left₀ hη).mp hstrict; exact_mod_cast this
  · intro r hr k hk
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hk
    obtain ⟨i,hi',rfl⟩ := List.getElem_of_mem hp
    exact ((axis_cell_gap (i:=i) (j:=s+1) hy hη (by omega) (by omega) (hau i hi') hag).2).trans_le (hsg _ hq)
  · refine ⟨Y,hlo,hhi,hy,?_,idx η g,idx η h,ids η c,rfl,hslot hag,hslot hah⟩
    intro i hi'; simp only [j,ids,List.getElem_map]; exact hslot (hau i (by simpa [j,ids] using hi'))

end
end MarkedBox12
