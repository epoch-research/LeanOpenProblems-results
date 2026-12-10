import Submission.Proof66.Work66.PairCell
import Submission.Proof66.Work66.Radix

/-! A later cell pin and its two guards per slot determine its residue up to
at most `8^k` possibilities (`k` is the number of shared slots). The length
of either shell does not enter. No field root coordinates are revealed. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

open Finset
namespace E66.Layout
namespace Far

def End (L : Layout) (i j : ℕ) := max (L.bot j) i

def Common (L : Layout) (i j : ℕ) := Ico (L.bot j) (End L i j)

/-- Data required of an ordered canonical pair. `a` is its early summand,
`n-a` the later one. This does not presuppose which stages were chosen. -/
structure Fits (L : Layout) (i j n : ℕ) (v : L.State j) (a : ℕ) : Prop where
  le_n : a ≤ n
  left : L.eligible i a
  right : L.eligible j (n-a)
  state : L.want j (n-a) = v

private theorem pin_suff {L : Layout} {k a b : ℕ} (h : L.want k a = L.want k b) : a ≡ b [MOD L.D k] :=
  congrArg (fun t : L.State k => (t.1:ℕ)) h

private theorem tag_eqs {L : Layout} {i j n a a' : ℕ} {v : L.State j}
    (h : Fits L i j n v a) (h' : Fits L i j n v a') (hi : L.J i ∣ L.D j) (hj : L.J j ∣ L.D j) :
    L.tag i a = L.tag i a' ∧ L.tag j (n-a) = L.tag j (n-a') := by
  have low := pin_suff (h.state.trans h'.state.symm)
  have sm : a+(n-a) = a'+(n-a') := by rw [Nat.add_sub_of_le h.le_n, Nat.add_sub_of_le h'.le_n]
  exact ⟨Nat.ModEq.of_dvd hi (Radix.same_low sm low), low.of_dvd hj⟩

private theorem active_iff_common (L : Layout) {i j s : ℕ} (ij : i ≤ j) (hh : L.bot i ≤ L.bot j)
    (hs : s ∈ Common L i j) : s ∈ L.active i ∧ s ∈ L.active j := by
  simp only [Common, End, Layout.active, mem_Ico] at hs ⊢; omega

private theorem fixed_slot {L : Layout} {s j a b : ℕ} (hs : s ∈ L.active j) (h : L.want j a = L.want j b)
    (ea : L.eligible j a) (eb : L.eligible j b) (hJj : L.J j ∣ L.D j)
    (hx : (L.slot s).x (L.dig s a) = (L.slot s).x (L.dig s b)) : L.dig s a = L.dig s b := by
  have t : L.tag j a = L.tag j b := (pin_suff h).of_dvd hJj
  have ex := congrArg (fun z : L.State j => ((z.2 ⟨s,hs⟩).1.1 : ℕ)) h
  have ey := congrArg (fun z : L.State j => ((z.2 ⟨s,hs⟩).1.2 : ℕ)) h
  apply Nat.ext_div_mod (n := (L.slot s).p) _ hx
  apply Nat.ext_div_mod (n := (L.slot s).S) _ ex
  apply Nat.ext_div_mod (n := (L.slot s).p) _ ((ea s hs).trans ((congrArg₂ (L.slot s).val t hx).trans (eb s hs).symm))
  apply Nat.ext_div_mod (n := (L.slot s).S) _ ey
  simp only [Nat.div_div_eq_div_mul]
  change (L.dig s a)/(L.slot s).size = (L.dig s b)/(L.slot s).size
  unfold dig
  rw [Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.zero_lt_one.trans (L.slot s).size_gt_one)),
      Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.zero_lt_one.trans (L.slot s).size_gt_one))]

private theorem x_col (L : Layout) (s z : ℕ) :
    (L.slot s).x (L.dig s z) = z/L.M s%(L.slot s).p := by
  rw [dig, Slot.x, Nat.mod_mod_of_dvd]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _

private theorem y_col (L : Layout) (s z : ℕ) :
    (L.slot s).y (L.dig s z) = z/(L.M s*((L.slot s).p*(L.slot s).S))%(L.slot s).p := by
  unfold Slot.y dig Slot.size
  rw [Nat.div_div_eq_div_mul, Nat.mul_assoc ((L.slot s).p*(L.slot s).S), Nat.mod_mul_right_div_self,
      Nat.mod_mul_right_mod, Nat.div_div_eq_div_mul]

private def twoSums (n m p : ℕ) : Finset ℕ := {(n/m)%p, (n/m-1)%p}

private theorem mem_twoSums (n a m p : ℕ) (ha : a ≤ n) (hm : 0 < m) :
    ((a/m%p)+(n-a)/m%p)%p ∈ twoSums n m p := by
  have hsm : a+(n-a)=n := Nat.add_sub_of_le ha
  have e := Radix.add_div hm a (n-a)
  rw [hsm] at e
  have h1 := Radix.carry_le_one m a (n-a)
  have f : a/m+(n-a)/m=n/m ∨ a/m+(n-a)/m=n/m-1 := by
    rcases Nat.eq_zero_or_pos (Radix.carry m a (n-a)) with q|q
    · left; simpa [q] using e.symm
    · right; have q1 : Radix.carry m a (n-a)=1 := by omega
      rw [e,q1]; simp
  rw [← Nat.add_mod]
  rcases f with f|f <;> simp [twoSums,f]

private def options (l : Slot) (m n u v : ℕ) :=
 ((twoSums n m l.p) ×ˢ (twoSums n (m*(l.p*l.S)) l.p)).biUnion fun c => l.roots u v c.1 c.2

private theorem options_card {l : Slot} {m n u v : ℕ} (h : ∀X Y : ℕ, (l.roots u v X Y).card ≤ 2) :
    (options l m n u v).card ≤ 8 := by
  have card2 (m' : ℕ) : (twoSums n m' l.p).card ≤ 2 := by
    simpa [twoSums] using (card_insert_le ((n/m')%l.p) ({(n/m'-1)%l.p}:Finset ℕ))
  let D := (twoSums n m l.p) ×ˢ (twoSums n (m*(l.p*l.S)) l.p)
  calc
    (options l m n u v).card ≤ ∑ c∈D,(l.roots u v c.1 c.2).card := card_biUnion_le
    _ ≤ ∑ _c∈D, 2 := sum_le_sum fun c _ => h c.1 c.2
    _ ≤ _ := by rw [sum_const, smul_eq_mul, card_product]; nlinarith [Nat.mul_le_mul (card2 m) (card2 (m*(l.p*l.S)))]

private def xPair (L : Layout) (n s a : ℕ) := ((L.slot s).x (L.dig s a), (L.slot s).x (L.dig s (n-a)))

private theorem xPair_mem {L : Layout} {i j s n a u v : ℕ} {w : L.State j} (e : Fits L i j n w a)
    (hs : s ∈ L.active i ∧ s ∈ L.active j)
    (hu : L.tag i a=u) (hv : L.tag j (n-a)=v) : xPair L n s a ∈ options (L.slot s) (L.M s) n u v := by
  let l := L.slot s
  let x z := l.x (L.dig s z)
  let y z := l.y (L.dig s z)
  let b := n-a
  let t := ((x a+x b)%l.p, (y a+y b)%l.p)
  apply mem_biUnion.mpr
  refine ⟨t, mem_product.mpr ⟨?_, ?_⟩, ?_⟩
  · simpa [t,x,b,l,x_col] using mem_twoSums n a (L.M s) l.p e.le_n (L.M_pos s)
  · have hm : 0 < L.M s*((L.slot s).p*(L.slot s).S) := Nat.mul_pos (L.M_pos s) (Nat.mul_pos (Nat.zero_lt_one.trans l.hp) (Nat.zero_lt_one.trans l.hS))
    simpa [t,y,b,l,y_col] using mem_twoSums n a (L.M s*(l.p*l.S)) l.p e.le_n hm
  · have hy1 : y a = l.val u (x a) := hu ▸ e.left s hs.1
    have hy2 : y b = l.val v (x b) := hv ▸ e.right s hs.2
    have hlt (z) : x z < l.p := Nat.mod_lt _ (Nat.zero_lt_one.trans l.hp)
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (hlt _),mem_range.mpr (hlt _)⟩, ?_⟩
    change _ ∧ (l.val u (x a)+l.val v (x b))%l.p=(y a+y b)%l.p
    exact ⟨rfl, by rw [←hy1, ←hy2]⟩

/-- Fixed-pin residue envelope. There are at most eight possible ordered
coordinate pairs on each common slot: two choices for each incoming carry
and at most two field roots. -/
theorem card_residue_image {L : Layout} {i j n : ℕ} {v : L.State j} (hij : i ≤ j)
    (hbot : L.bot i ≤ L.bot j) (hi : L.J i ∣ L.D j) (hj : L.J j ∣ L.D j)
    (E : Finset ℕ) (hE : ∀ a∈E, Fits L i j n v a)
    (cap : ∀ s∈Common L i j, ∀u<L.J i,∀v<L.J j,∀x y,((L.slot s).roots u v x y).card ≤ 2) :
    (E.image (fun a => (n-a)%L.M (End L i j))).card ≤ 8 ^ (Common L i j).card := by
  classical
  obtain h|⟨a₀,h₀⟩ := E.eq_empty_or_nonempty
  · simp [h]
  let I := Common L i j
  let g := fun a => fun (s : I) => xPair L n s a
  let f := fun a => (n-a)%L.M (End L i j)
  have factor : ∀ a∈E,∀b∈E, g a = g b → f a = f b := by
    intro a ha b hb eq
    have elo := pin_suff ((hE a ha).state.trans (hE b hb).state.symm)
    have eqdig (s : ℕ) (hs : s ∈ I) : L.dig s (n-a)=L.dig s (n-b) := by
      apply fixed_slot (active_iff_common L hij hbot hs).2 ((hE a ha).state.trans (hE b hb).state.symm)
        (hE a ha).right (hE b hb).right hj
      exact congrArg Prod.snd (congrFun eq ⟨s,hs⟩)
    dsimp [f]
    change (n-a)%L.M (max (L.bot j) i) = (n-b)%L.M (max (L.bot j) i)
    rw [← L.M_mul_span (le_max_left (L.bot j) i), Nat.mod_mul, Nat.mod_mul]
    exact congrArg₂ (·+ L.M (L.bot j)*·) elo (L.blk_eq_of_dig_eq (le_max_left _ _) (fun s hs => eqdig s hs))
  have le : (E.image f).card ≤ (E.image g).card := by
    let choose (y) := if hz : y ∈ E.image g then f (mem_image.mp hz).choose else 0
    apply Finset.card_le_card_of_surjOn choose
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    have hz := mem_image_of_mem g ha
    refine ⟨g a,hz,?_⟩
    exact (dif_pos hz).trans (factor _ (mem_image.mp hz).choose_spec.1 _ ha (mem_image.mp hz).choose_spec.2)
  let u := L.tag i a₀
  let t := L.tag j (n-a₀)
  let T (s : I) := options (L.slot s) (L.M s) n u t
  have rng : ∀z∈E.image g, z∈Fintype.piFinset T := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact Fintype.mem_piFinset.mpr fun s => xPair_mem (hE a ha) (active_iff_common L hij hbot s.2)
      (tag_eqs (hE a ha) (hE a₀ h₀) hi hj).1 (tag_eqs (hE a ha) (hE a₀ h₀) hi hj).2
  calc
    (E.image f).card ≤ (E.image g).card := le
    _ ≤ (Fintype.piFinset T).card := card_le_card rng
    _ = _ := Fintype.card_piFinset _
    _ ≤ ∏ _s : I, 8 := prod_le_prod' fun s _ => options_card (cap s s.2 u (Nat.mod_lt _ (L.hJ i)) t (Nat.mod_lt _ (L.hJ j)))
    _ = _ := by simp [I]

end Far
end E66.Layout
