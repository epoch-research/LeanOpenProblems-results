import Submission.UpFin

/-! Fixed-length paths, factors, and uniform counts of extensions. -/
namespace E571.Up
noncomputable section
open Function Finset SimpleGraph
open scoped Classical
variable {V : Type} {l j : ℕ}

abbrev Word (V : Type) (l : ℕ) := Fin (l+1) → V

def val (p : Word V l) (i : ℕ) : V := p ⟨min i l,by omega⟩
@[simp] theorem val_idx (p : Word V l) (i : Fin (l+1)) : val p i = p i := by
  exact congrArg p (Fin.ext (min_eq_left (by omega)))

theorem word_ext {p q : Word V l} (h : ∀ i ≤ l, val p i = val q i) : p = q := by
  funext i; simpa using h i (by omega)

theorem idx_eq_of_val_eq {p : Word V l} (hp : Injective p) {i j : ℕ} (hi : i ≤ l) (hj : j ≤ l)
    (h : val p i = val p j) : i = j := by
  simpa [min_eq_left hi,min_eq_left hj] using congrArg Fin.val (hp h)

def seg (r j : ℕ) (p : Word V l) : Word V j := fun i => val p (r+i)
@[simp] theorem val_seg (p : Word V l) (r j i : ℕ) (h : i ≤ j) :
    val (seg r j p) i = val p (r+i) := by simp [val,seg,min_eq_left h]
@[simp] theorem seg_all (p : Word V l) : seg 0 l p = p := by funext i; simp [seg]
theorem seg_seg (p : Word V l) {r a t b : ℕ} (h : t+b ≤ a) :
    seg t b (seg r a p) = seg (r+t) b p := by
  apply word_ext; intro i hi; rw [val_seg _ _ _ _ hi,val_seg _ _ _ _ (by omega),val_seg _ _ _ _ hi,add_assoc]
theorem seg_inj {p : Word V l} (hp : Injective p) {r j : ℕ} (h : r+j ≤ l) : Injective (seg r j p) := by
  intro i t eq; have := idx_eq_of_val_eq hp (i := r+i) (j := r+t) (by omega) (by omega) eq; exact Fin.ext (by omega)

def ends (p : Word V l) := (val p 0,val p l)
def Arc (G : SimpleGraph V) (p : Word V l) := ∀ i < l, G.Adj (val p i) (val p (i+1))
theorem Arc.seg {G : SimpleGraph V} {p : Word V l} (hp : Arc G p) {r j : ℕ} (h : r+j ≤ l) :
    Arc G (seg r j p) := by
  intro i hi; rw [val_seg _ _ _ _ (by omega),val_seg _ _ _ _ (by omega),← add_assoc]; exact hp _ (by omega)

def paths [Fintype V] (G : SimpleGraph V) (l : ℕ) : Finset (Word V l) := univ.filter (fun p => Arc G p ∧ Injective p)
@[simp] theorem mem_paths [Fintype V] {G : SimpleGraph V} {p : Word V l} : p ∈ paths G l ↔ Arc G p ∧ Injective p := by simp [paths]

def push (p : Word V l) (x : V) : Word V (l+1) := fun i => if i ≤ l then val p i else x
@[simp] theorem val_push_of_le (p : Word V l) (x : V) {i : ℕ} (hi : i ≤ l) : val (push p x) i = val p i := by
  simp [val,push,min_eq_left hi,min_eq_left (show i ≤ l+1 by omega),hi]
@[simp] theorem val_push_last (p : Word V l) (x : V) : val (push p x) (l+1) = x := by simp [val,push]
@[simp] theorem seg_push (p : Word V l) (x : V) : seg 0 l (push p x) = p := by
  apply word_ext; intro i hi; simp [hi]

theorem push_path [Fintype V] {G : SimpleGraph V} {p : Word V l} (hp : p ∈ paths G l) {x : V}
    (had : G.Adj (val p l) x) (hx : x ∉ univ.image p) : push p x ∈ paths G (l+1) := by
  rw [mem_paths] at *; refine ⟨?_,?_⟩
  · intro i hi; by_cases hi' : i = l
    · subst i; simpa using had
    · simpa [val_push_of_le _ _ (show i ≤ l by omega),val_push_of_le _ _ (show i+1 ≤ l by omega)] using hp.1 i (by omega)
  · intro i t h; change (if _ then _ else _) = (if _ then _ else _) at h
    split_ifs at h with hi ht ht
    · exact Fin.ext (idx_eq_of_val_eq hp.2 hi ht h)
    · exact (hx (mem_image.mpr ⟨_,mem_univ _,h⟩)).elim
    · exact (hx (mem_image.mpr ⟨_,mem_univ _,h.symm⟩)).elim
    · exact Fin.ext (by omega)

theorem paths_lower [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (l d δ : ℕ)
    (hδ : δ+l ≤ d) (hd : ∀ v, d ≤ G.degree v) : Fintype.card V * δ^l ≤ (paths G l).card := by
  induction l with
  | zero =>
    simp only [pow_zero,mul_one]; change (univ : Finset V).card ≤ _
    apply card_le_card_of_injOn (fun v _ => v)
    · intro v _; exact mem_paths.mpr ⟨by intro i hi; omega, fun i t _ => Fin.ext (by omega)⟩
    · exact fun a _ b _ h => congrFun h 0
  | succ l ih =>
    rw [pow_succ,← mul_assoc]
    refine (Nat.mul_le_mul_right δ (ih (by omega))).trans (fibers_ge (f := seg 0 l) ?_)
    intro p hp
    let s := G.neighborFinset (val p l) \ univ.image p
    have hcard : δ ≤ s.card := by
      have hh := le_card_sdiff (univ.image p) (G.neighborFinset (val p l)); have hh' := hd (val p l)
      rw [card_neighborFinset_eq_degree] at hh
      have hsize : (univ.image p).card ≤ l+1 := by simpa using (card_image_le (f := p) (s := univ))
      dsimp [s]; omega
    refine hcard.trans (card_le_card_of_injOn (push p) ?_ ?_)
    · intro x hx; obtain ⟨had,hno⟩ := mem_sdiff.mp hx
      exact mem_fib.mpr ⟨push_path hp ((G.mem_neighborFinset _ _).mp had) hno,seg_push _ _⟩
    · intro a _ b _ eq; simpa using congrArg (fun p => val p (l+1)) eq

theorem split_unique {p q : Word V l} {a b : ℕ} (hab : a+b = l)
    (h : (seg 0 a p,seg a b p) = (seg 0 a q,seg a b q)) : p = q := by
  apply word_ext; intro i hi
  by_cases hai : i ≤ a
  · simpa [hai] using congrArg (fun u => val u.1 i) h
  · simpa [show i-a ≤ b by omega,show a+(i-a) = i by omega] using congrArg (fun u => val u.2 (i-a)) h

private theorem trim_count [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}
    (hD : ∀ v, G.degree v ≤ D) (s : Finset (Word V (l+1))) (hs : ∀ p ∈ s, Arc G p)
    (a : ℕ) (ha : a ≤ 1) : s.card ≤ (s.image (seg a l)).card * D := by
  refine fibers_le (fun _ hp => mem_image_of_mem _ hp) ?_; intro q _
  let e := if a = 0 then l+1 else 0
  let f := if a = 0 then l else 0
  refine (card_le_card_of_injOn (t := G.neighborFinset (val q f)) (fun p => val p e) ?_ ?_).trans ((card_neighborFinset_eq_degree ..).le.trans (hD _))
  · intro p hp; obtain ⟨hp0,hq⟩ := mem_fib.mp hp; subst q; apply (G.mem_neighborFinset _ _).mpr; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl|rfl
    · simpa [e,f] using hs p hp0 l (by omega)
    · simpa [e,f] using (hs p hp0 0 (by omega)).symm
  · intro p hp p' hp' he; have h := (mem_fib.mp hp).2.trans (mem_fib.mp hp').2.symm
    apply word_ext; intro i hi; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl|rfl
    · by_cases hi' : i ≤ l
      · simpa [hi'] using congrArg (fun q => val q i) h
      · simpa [e,show i = l+1 by omega] using he
    · by_cases hi' : i = 0
      · simpa [e,hi'] using he
      · simpa [show i-1 ≤ l by omega,show 1+(i-1) = i by omega] using congrArg (fun q => val q (i-1)) h

/-- At most `D^(l-j)` extensions of a specified factor in a specified position. -/
theorem factor_count [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}
    (hD : ∀ v, G.degree v ≤ D) (s : Finset (Word V l)) (hs : ∀ p ∈ s, Arc G p)
    (r j : ℕ) (hrj : r+j ≤ l) (q : Word V j) (hq : ∀ p ∈ s, seg r j p = q) : s.card ≤ D^(l-j) := by
  induction l generalizing r j with
  | zero =>
    have hr : r = 0 := by omega
    have hj : j = 0 := by omega
    subst r; subst j
    simpa using (card_le_card (t := {q}) (fun p hp => mem_singleton.mpr (by simpa using hq p hp)))
  | succ l ih =>
    by_cases hj : j = l+1
    · subst j; obtain rfl : r = 0 := by omega
      simpa using (card_le_card (t := {q}) (fun p hp => mem_singleton.mpr (by simpa using hq p hp)))
    let a := if r = 0 then 0 else 1
    have ha : a ≤ 1 := by simp [a]; split <;> omega
    have hsum : a+(r-a) = r := by dsimp [a]; split <;> omega
    have hlen : r-a+j ≤ l := by dsimp [a]; split <;> omega
    have hc := trim_count hD s hs a ha
    have h := ih (s.image (seg a l)) (fun p hp => by
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hp; exact (hs u hu).seg (by omega))
      (r-a) j hlen q (fun p hp => by obtain ⟨u,hu,rfl⟩ := mem_image.mp hp; rw [seg_seg _ hlen,hsum,hq u hu])
    exact hc.trans ((Nat.mul_le_mul_right D h).trans_eq (by rw [show l+1-j = (l-j)+1 by omega,pow_succ]))

theorem arc_count [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}
    (hD : ∀ v, G.degree v ≤ D) (s : Finset (Word V l)) (hs : ∀ p ∈ s, Arc G p) :
    s.card ≤ Fintype.card V * D^l := by
  apply fibers_le (t := univ) (f := fun p => val p 0) (by simp)
  intro v _; simpa using factor_count hD (fib s (fun p => val p 0) v) (fun p hp => hs p (mem_fib.mp hp).1) 0 0 (by omega) (fun _ => v)
    (fun p hp => by funext i; obtain rfl : i = 0 := Fin.ext (by omega); simpa [seg] using (mem_fib.mp hp).2)

end
end E571.Up
