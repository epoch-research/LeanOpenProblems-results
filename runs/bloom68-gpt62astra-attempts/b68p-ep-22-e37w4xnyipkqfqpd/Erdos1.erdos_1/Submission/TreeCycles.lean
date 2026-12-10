import Submission.RotorTree
import Submission.RootCycleFlow

/-! # Cycles of a redirected decision tree -/

namespace RotorWalk

open RootCycleFlow

private def depth : (t : Prog) → t.Site → ℕ
  | .leaf _, i => i.elim
  | .fork _ _, .inl _ => 0
  | .fork p _, .inr (.inl i) => depth p i + 1
  | .fork _ m, .inr (.inr i) => depth m i + 1

private def altitude : (t : Prog) → t.Site → ℤ
  | .leaf _, i => i.elim
  | .fork _ _, .inl _ => 0
  | .fork p _, .inr (.inl i) => altitude p i + 1
  | .fork _ m, .inr (.inr i) => altitude m i - 1

/-- An internal step advances one level and adds its sign. A successful last
step attains the prescribed altitude, even though the terminal is not a site. -/
private theorem dest_spec (b : Bool) (t : Prog) :
    ∀ {H : ℤ}, t.Good H → ∀ i : t.Site,
      match t.dest i b with
      | .inl j => depth t j = depth t i + 1 ∧ altitude t j = altitude t i + sign b
      | .inr ok => ok = true → altitude t i + sign b = H := by
  induction t with
  | leaf _ => intro _ _ i; exact i.elim
  | fork p m ip im =>
    rintro H ⟨hp, hm⟩ (r | (i | i))
    · cases b with
      | true =>
        cases p with
        | leaf ok =>
          simp [Prog.dest, Prog.start, altitude, sign]
          intro hok
          have hz := hp hok
          omega
        | fork q s => exact ⟨rfl, rfl⟩
      | false =>
        cases m with
        | leaf ok =>
          simp [Prog.dest, Prog.start, altitude, sign]
          intro hok
          have hz := hm hok
          omega
        | fork q s => exact ⟨rfl, rfl⟩
    · have h := ip hp i
      cases he : p.dest i b with
      | inl j =>
        simp only [Prog.dest, he] at h ⊢
        change depth p j + 1 = depth p i + 1 + 1 ∧ altitude p j + 1 = altitude p i + 1 + sign b
        omega
      | inr ok =>
        simp [Prog.dest, he, altitude] at h ⊢
        intro hok
        have := h hok
        omega
    · have h := im hm i
      cases he : m.dest i b with
      | inl j =>
        simp only [Prog.dest, he] at h ⊢
        change depth m j + 1 = depth m i + 1 + 1 ∧ altitude m j - 1 = altitude m i - 1 + sign b
        omega
      | inr ok =>
        simp [Prog.dest, he, altitude] at h ⊢
        intro hok
        have := h hok
        omega

private theorem step_eq_edge {t : Prog} (rt : t.Site) (x : t.Site → Bool) (i : t.Site) :
    step (t.edge rt true) (t.edge rt false) x (some i) = t.edge rt (x i) i := by
  cases hx : x i <;> simp [step, hx]

/-- Every selected cycle visits the root and has total sign `H`. -/
theorem cycleLaw_of_good {p m : Prog} {H : ℤ} (hg : (Prog.fork p m).Good H) :
    CycleLaw ((Prog.fork p m).edge (.inl ()) true) ((Prog.fork p m).edge (.inl ()) false)
      (.inl ()) H := by
  classical
  let t := Prog.fork p m
  let rt : t.Site := .inl ()
  intro x C hC
  let f := step (t.edge rt true) (t.edge rt false) x
  have transition (i j : t.Site) (he : f (some i) = some j) :
      (depth t j = depth t i + 1 ∧ altitude t j = altitude t i + sign (x i)) ∨
      (j = rt ∧ altitude t i + sign (x i) = H) := by
    change step _ _ x (some i) = some j at he
    rw [step_eq_edge] at he
    have hs := dest_spec (x i) t hg i
    cases hd : t.dest i (x i) with
    | inl k =>
      have hj : k = j := by simpa [Prog.edge, hd] using he
      subst j
      exact .inl (by simpa only [hd] using hs)
    | inr ok =>
      cases ok with
      | false => simp [Prog.edge, hd] at he
      | true =>
        have hj : rt = j := by simpa [Prog.edge, hd] using he
        exact .inr ⟨hj.symm, by simpa [hd] using hs⟩
  -- A deepest site of a cycle cannot take another internal step.
  have hr : rt ∈ C := by
    obtain ⟨i, hi, hmax⟩ := C.exists_max_image (depth t) hC.prop.1
    obtain ⟨j, hj, he⟩ := hC.prop.2 i hi
    rcases transition i j he with ⟨hd, _⟩ | ⟨rfl, _⟩
    · have := hmax j hj
      omega
    · exact hj
  refine ⟨hr, ?_⟩
  -- At the destination of a reset, restore its pre-redirection altitude `H`.
  let potential : Option t.Site → ℤ :=
    fun s => s.elim 0 (fun j => altitude t j + if j = rt then H else 0)
  have next (i) (hi : i ∈ C) : potential (f (some i)) = altitude t i + sign (x i) := by
    obtain ⟨j, hj, he⟩ := hC.prop.2 i hi
    change f (some i) = some j at he
    rw [he]
    rcases transition i j he with ⟨hd, ha⟩ | ⟨rfl, ha⟩
    · have hn : j ≠ rt := by
        rintro rfl
        change 0 = depth t i + 1 at hd
        omega
      simp [potential, hn, ha]
    · change (0 : ℤ) + (if rt = rt then H else 0) = _
      simpa using ha.symm
  have hsum := cycle_sum hC potential
  change ∑ i ∈ C, potential (f (some i)) = _ at hsum
  rw [Finset.sum_congr rfl next] at hsum
  simpa [potential, Finset.sum_add_distrib, Finset.sum_ite_eq', hr] using hsum

/-- Terminal selected by the mask if started at this site, before redirection. -/
private def forecast : (t : Prog) → (t.Site → Bool) → t.Site → Bool
  | .leaf _, _, i => i.elim
  | .fork p m, x, .inl _ => (Prog.fork p m).run x
  | .fork p _, x, .inr (.inl i) => forecast p (fun j => x (.inr (.inl j))) i
  | .fork _ m, x, .inr (.inr i) => forecast m (fun j => x (.inr (.inr j))) i

private def readDest (t : Prog) (x : t.Site → Bool) : t.Site ⊕ Bool → Bool :=
  Sum.elim (forecast t x) id

private theorem read_start (t : Prog) (x : t.Site → Bool) : readDest t x t.start = t.run x := by
  cases t <;> rfl

private theorem read_plus (p m : Prog) (x : (Prog.fork p m).Site → Bool) (s : p.Site ⊕ Bool) :
    readDest (.fork p m) x (s.map (Sum.inr ∘ Sum.inl) id) =
      readDest p (fun j => x (.inr (.inl j))) s := by
  cases s <;> rfl

private theorem read_minus (p m : Prog) (x : (Prog.fork p m).Site → Bool) (s : m.Site ⊕ Bool) :
    readDest (.fork p m) x (s.map (Sum.inr ∘ Sum.inr) id) =
      readDest m (fun j => x (.inr (.inr j))) s := by
  cases s <;> rfl

private theorem read_dest (t : Prog) : ∀ (x : t.Site → Bool) (i : t.Site),
    readDest t x (t.dest i (x i)) = forecast t x i := by
  induction t with
  | leaf _ => intro _ i; exact i.elim
  | fork p m ip im =>
    rintro x (⟨⟩ | (i | i))
    · cases hb : x (.inl ()) <;>
        simp [Prog.dest, forecast, Prog.run, hb, read_plus, read_minus, read_start]
    · rw [Prog.dest, read_plus]
      exact ip _ _
    · rw [Prog.dest, read_minus]
      exact im _ _

/-- When the root selects a successful path, successful forecasts form a
forward-invariant set containing the root but not the sink. -/
theorem not_tree_of_run {p m : Prog} {x : (Prog.fork p m).Site → Bool}
    (hx : (Prog.fork p m).run x = true) :
    ¬ Tree ((Prog.fork p m).edge (.inl ()) true) ((Prog.fork p m).edge (.inl ()) false) x := by
  let t := Prog.fork p m
  let rt : t.Site := .inl ()
  let f := step (t.edge rt true) (t.edge rt false) x
  let P : Option t.Site → Prop := fun s => s.elim False (fun i => forecast t x i = true)
  have hroot : P (some rt) := hx
  have stable (s : Option t.Site) (hs : P s) : P (f s) := by
    cases s with
    | none => exact hs
    | some i =>
      change P (step _ _ x (some i))
      rw [step_eq_edge]
      have hi := (read_dest t x i).trans hs
      cases hd : t.dest i (x i) with
      | inl j =>
        rw [Prog.edge, hd]
        rw [hd] at hi
        exact hi
      | inr ok =>
        rw [hd] at hi
        have hok : ok = true := hi
        simpa [Prog.edge, hd, hok] using hroot
  intro ht
  obtain ⟨n, hn⟩ := ht rt
  have hs := Function.Iterate.rec (f := f) P hroot stable n
  change f^[n] (some rt) = none at hn
  rw [hn] at hs
  exact hs

end RotorWalk
