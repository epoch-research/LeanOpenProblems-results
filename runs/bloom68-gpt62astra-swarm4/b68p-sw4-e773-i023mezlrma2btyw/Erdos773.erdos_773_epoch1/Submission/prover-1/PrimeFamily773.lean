import Submission.ChartBridge773
import Submission.P773KernelBounds
import Submission.P773ChartCS

/-!
# A dense family of actual positive charts for the truncated prime form

The denominator is the square of the number of prime representatives, *not*
 the number of surviving pairs. An ordered pair is discarded only after passing
 from `form true` to `form false` with a quantitative error. The branch and the
 four tests in the conclusion are common to the whole family.
-/
namespace PrimeFamily773
noncomputable section
open Finset P773Kernel ChartBridge773 P773Native
open scoped ComplexConjugate BigOperators

/-- A single integer parameter for both losses. -/
def K (Y Z : ℕ) := (10000 * Y * Z)^8

/-- The positive chart direction of a sorted pair. -/
def dir (i : ℕ × ℕ) : Dirs := dirsMN i.1 i.2

/-- Forget signs and order, but do not reduce either coordinate modulo anything. -/
def sorted (p : G × G) : ℕ × ℕ := (major (beta p.1 p.2), minor (beta p.1 p.2))

theorem q_sorted (p : G × G) : (dir (sorted p)).q = num (beta p.1 p.2) :=
  dirs_q _

/-- Output of the finite prime adapter. The first slot is literally the crop of
 the chosen *original* role, not its reflection or complex conjugate. -/
structure Family (P N k : ℕ) (S : Finset G) (F : Tests) (r : Role)
    (d : Branch) (E : Finset (ℕ × ℕ)) : Prop where
  occurs : ∀ i ∈ E, ∃ π ∈ S, ∃ τ ∈ S.erase π,
    branch (beta π τ) = d ∧ (major (beta π τ), minor (beta π τ)) = i
  pairs : ∀ i ∈ E, 1 ≤ i.2 ∧ i.2 < i.1 ∧ i.1 ≤ 4*P
  proper : ∀ i ∈ E, (dir i).Proper
  heights : ∀ i ∈ E, P^2 ≤ (dir i).q ∧ (dir i).q ≤ 16*P^2
  qfiber : ∀ j : ℕ, (E.filter fun i => (dir i).q = j).card ≤ 2
  dense : P^2 ≤ E.card*k
  slots : (d.forRole r (F.cropped N)).Slots N
  first_eq : (d.forRole r (F.cropped N)).first = crop N (r.get F)
  signal : (E.card : ℝ) ≤ k * ∑ i ∈ E, ‖(d.forRole r (F.cropped N)).eval N (dir i)‖

variable {P N Y Z : ℕ} {S : Finset G}

private theorem prime_data (hS : P773KernelBounds.Shell P S) {p : G × G} (hp : p ∈ S.offDiag) :
    let b := beta p.1 p.2
    P^2 ≤ num b ∧ 1 < num b ∧ Squarefree (num b) ∧ Odd (num b) := by
  obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp hp
  exact ⟨beta_size (hS.lo _ ha) (hS.lo _ hb), beta_prime_data (hS.prime _ ha) (hS.prime _ hb)
    (fun he => hne (hS.inj ha hb he)) (hS.mod4 _ ha) (hS.mod4 _ hb)⟩

/-- Geometry uses the two distinct prime norms, before any thinning. -/
theorem sorted_geometry (hS : P773KernelBounds.Shell P S) {p : G × G} (hp : p ∈ S.offDiag) :
    let i := sorted p
    (1 ≤ i.2 ∧ i.2 < i.1 ∧ i.1 ≤ 4*P) ∧ (dir i).Proper ∧
      P^2 ≤ (dir i).q ∧ (dir i).q ≤ 16*P^2 := by
  let b := beta p.1 p.2
  obtain ⟨hsize,h1,hsq,ho⟩ := prime_data hS hp
  obtain ⟨ha,hb,_⟩ := mem_offDiag.mp hp
  have hu : num b ≤ 16*P^2 := hS.num_beta_le ha hb
  have hm : major b ≤ 4*P := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      _ ≤ major b^2 + minor b^2 := Nat.le_add_right ..
      _ = num b := major_sq_add_minor_sq _
      _ ≤ 16*P^2 := hu
      _ = _ := by ring
  exact ⟨⟨minor_pos h1 hsq, minor_lt_major ho, hm⟩, dirs_proper h1 hsq ho,
    (q_sorted p).symm ▸ hsize, (q_sorted p).symm ▸ hu⟩

/-- The *height*, not just the Gaussian product, determines the pair of primes
 up to reversal. This is the use of unique factorization and shell injectivity. -/
theorem offDiag_qfiber (hS : P773KernelBounds.Shell P S) (j : ℕ) :
    (S.offDiag.filter fun p => num (beta p.1 p.2) = j).card ≤ 2 := by
  let T := S.offDiag.filter fun p => num (beta p.1 p.2) = j
  change T.card ≤ 2
  rcases T.eq_empty_or_nonempty with he | ⟨⟨u,v⟩,hv⟩
  · simp [he]
  apply (card_le_card (t := {(u,v),(v,u)}) ?_).trans card_le_two
  rintro ⟨p,q⟩ hp
  obtain ⟨h₁,e₁⟩ := mem_filter.mp hp
  obtain ⟨h₂,e₂⟩ := mem_filter.mp hv
  obtain ⟨hp,hq,_⟩ := mem_offDiag.mp h₁
  obtain ⟨hu,hv,_⟩ := mem_offDiag.mp h₂
  simpa only [mem_insert, mem_singleton] using
    P773KernelBounds.pair_eq_or_swap hS hp hq hu hv (e₁.trans e₂.symm)

/-- The same multiplicity bounds any fiber of the map to sorted parameters. -/
theorem sorted_fiber (hS : P773KernelBounds.Shell P S) {U : Finset (G × G)}
    (hU : U ⊆ S.offDiag) (i : ℕ × ℕ) : (U.filter fun p => sorted p = i).card ≤ 2 := by
  refine le_trans (card_le_card ?_) (offDiag_qfiber hS (dir i).q)
  intro p hp
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hU hp, (q_sorted p).symm.trans (congrArg (fun x => (dir x).q) he)⟩

/-- No accidental collisions of heights after projection and deduplication. -/
theorem image_qfiber (hS : P773KernelBounds.Shell P S) {U : Finset (G × G)}
    (hU : U ⊆ S.offDiag) (j : ℕ) : ((U.image sorted).filter fun i => (dir i).q = j).card ≤ 2 := by
  let V := S.offDiag.filter fun p => num (beta p.1 p.2) = j
  calc
    _ ≤ (V.image sorted).card := by
      apply card_le_card
      intro i hi
      obtain ⟨hi,he⟩ := mem_filter.mp hi
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
      exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hU hp,(q_sorted p).symm.trans he⟩,rfl⟩
    _ ≤ V.card := card_image_le
    _ ≤ 2 := offDiag_qfiber hS j

private theorem card_le_twice_image (hS : P773KernelBounds.Shell P S) {U : Finset (G × G)}
    (hU : U ⊆ S.offDiag) : U.card ≤ (U.image sorted).card * 2 := calc
  _ = _ := card_eq_sum_card_image sorted U
  _ ≤ ∑ _i ∈ U.image sorted, 2 := sum_le_sum fun i _ => sorted_fiber hS hU i
  _ = _ := by simp

/- ## Uniform bound on an individual chart -/

/-- Forget the nuisance coordinate. The chart equations and the Pythagorean
 identity put the other three coordinates on the f118 plane; `v>0` gives injectivity. -/
private theorem card_solutions_le_plane {c : Dirs} (hc : c.Proper) (N : ℕ) :
    (solutions N c).card ≤ (P773ChartCS.plane N c).card := by
  open MidpointCombGram773 in
  have mem (x y z s : ℤ) : ((x,y),(z,s)) ∈ solutions N c ↔
      x ∈ box N ∧ y ∈ box N ∧ z ∈ box N ∧ s ∈ box N ∧
      (c.q:ℤ)*z=c.u*x+c.v*y ∧ (c.q:ℤ)*s= -(c.v:ℤ)*x+c.u*y := by
    simp [solutions, and_assoc]
  apply card_le_card_of_injOn (fun p : Quad => (p.1.1,p.2))
  · rintro ⟨⟨x,y⟩,z,s⟩ hp
    obtain ⟨hx,_,hz,hs,he,hf⟩ := (mem ..).mp hp
    have hpy : (c.u:ℤ)^2+(c.v:ℤ)^2=(c.q:ℤ)^2 := by exact_mod_cast hc.2.2.2.2.2.2
    have hq : (c.q:ℤ) ≠ 0 := by exact_mod_cast hc.1.ne'
    have ho : (c.q:ℤ)*x=c.u*z-c.v*s := by
      apply mul_left_cancel₀ hq
      linear_combination -(c.u:ℤ)*he + (c.v:ℤ)*hf - x*hpy
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,mem_product.mpr ⟨hz,hs⟩⟩,ho⟩
  · rintro ⟨⟨x,y⟩,z,s⟩ hp ⟨⟨x',y'⟩,z',s'⟩ hp' he
    change (x,z,s) = (x',z',s') at he
    obtain ⟨rfl,hr⟩ := Prod.mk.inj he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hr
    have hv : (c.v:ℤ) ≠ 0 := by exact_mod_cast hc.2.2.1.ne'
    have hy : y = y' := mul_left_cancel₀ hv <| add_left_cancel <|
      ((mem ..).mp hp).2.2.2.2.1.symm.trans ((mem ..).mp hp').2.2.2.2.1
    simp only [hy]

/-- Each significant individual chart has norm at most nine; this costs no
 power of the label, since the plane count saves its full lattice index. -/
theorem eval_le_nine {c : Dirs} (hc : c.Proper) (hN : c.q ≤ N) {T : Tests} (hT : T.Slots N) :
    ‖T.eval N c‖ ≤ 9 := by
  have hcap : (solutions N c).card * c.q ≤ 9*N^2 :=
    (Nat.mul_le_mul_right _ (card_solutions_le_plane hc N)).trans (P773ChartCS.plane_card hc hN)
  have hn : (0:ℝ) < N := by exact_mod_cast hc.1.trans_le hN
  have hw (p : Quad) : ‖T.term p‖ ≤ 1 := by
    simp only [Tests.term,norm_mul,Complex.norm_conj]
    calc
      _ ≤ (1:ℝ)*1*(1*1) := by gcongr <;> first | exact hT.1.1 _ | exact hT.2.1.1 _ |
                                                    exact hT.2.2.1.1 _ | exact hT.2.2.2.1 _
      _ = _ := by norm_num
  have hsum : ‖∑ p ∈ solutions N c, T.term p‖ ≤ ((solutions N c).card:ℝ) := by
    simpa only [sum_const, nsmul_eq_mul, mul_one] using norm_sum_le_of_le (solutions N c) (fun p _ => hw p)
  change ‖((c.q:ℂ)/N^2) * ∑ p ∈ solutions N c, T.term p‖ ≤ _
  rw [norm_mul,norm_div,norm_pow,Complex.norm_natCast,Complex.norm_natCast]
  calc
    _ ≤ (c.q:ℝ)/N^2 * (solutions N c).card := by gcongr
    _ = ((solutions N c).card * (c.q:ℝ))/N^2 := by ring
    _ ≤ 9 := (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hcap)
/- ## Removing the four-distinct-roots gate -/

private theorem error_scale (hY : 4 ≤ Y) (hlarge : (K Y Z)^4 ≤ P) : 5760*Z ≤ P := calc
  _ ≤ 10000*Y*Z := Nat.mul_le_mul_right _ (by omega)
  _ ≤ K Y Z := Nat.le_pow (by decide)
  _ ≤ (K Y Z)^4 := Nat.le_pow (by decide)
  _ ≤ P := hlarge

/-- The signal survives switching the actual compiled form from `true` to
 `false`. In particular, it is not a hypothesis on the untruncated form. -/
theorem untruncated_signal (hP : 2 ≤ P) (hN : N = P^32) (hS : P773KernelBounds.Shell P S)
    (hY : 4 ≤ Y) (hZ : 2 ≤ Z) (hlarge : (K Y Z)^4 ≤ P) (F : Tests) (hF : F.BoundedOn N)
    (hsig : 1 / (Z:ℝ) ≤ ‖form P N S true F.first F.second F.third F.fourth‖) :
    1 / (2*(Z:ℝ)) ≤ ‖form P N S false F.first F.second F.third F.fourth‖ := by
  have hp : 0 < P := by omega
  have hPN : P ≤ N := hN ▸ Nat.le_pow (by decide)
  have hn : (0:ℝ) < N := by exact_mod_cast hp.trans_le hPN
  have hz : (0:ℝ) < Z := by exact_mod_cast (show 0 < Z by omega)
  have hbudget : 5760*Z*P ≤ N := calc
    _ ≤ P*P := Nat.mul_le_mul_right _ (error_scale hY hlarge)
    _ = P^2 := (sq _).symm
    _ ≤ N := hN ▸ Nat.pow_le_pow_right hp (by decide)
  have he : 2880*((P:ℝ)/N) ≤ 1/(2*(Z:ℝ)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hn (by positivity)]
    have hh : 5760*(Z:ℝ)*P ≤ N := by exact_mod_cast hbudget
    linarith only [hh]
  have ht := P773KernelBounds.form_truncation_le hS hp hPN
    (hF .first) (hF .second) (hF .third) (hF .fourth)
  simp only [Role.get, mul_one] at ht
  have hs := norm_sub_norm_le (form P N S true F.first F.second F.third F.fourth)
    (form P N S false F.first F.second F.third F.fourth)
  have hid : 1/(Z:ℝ) = 1/(2*(Z:ℝ)) + 1/(2*(Z:ℝ)) := by ring
  linarith only [hsig,he,ht,hs,hid]

/-- One summand of the actual full (i.e. not root-truncated) off-diagonal numerator. -/
private def summand (P N : ℕ) (F : Tests) (p : G × G) : ℂ :=
  raw P N false (beta p.1 p.2) (tensor N F.first F.second) (tensor N F.third F.fourth)

private theorem form_eq_offDiag (P N : ℕ) (S : Finset G) (F : Tests) :
    form P N S false F.first F.second F.third F.fourth =
    (∑ p ∈ S.offDiag, summand P N F p) / (S.card:ℂ)^2 := by
  classical
  have e : S.offDiag = (S ×ˢ S).filter fun l => l.1 ≠ l.2 := by
    ext l; simp only [mem_offDiag, mem_product, mem_filter, and_assoc]
  unfold form law
  congr 1
  rw [e, sum_filter, sum_product]
  apply sum_congr rfl; intro p _
  rw [← filter_ne, sum_filter]
  rfl

private theorem mass_offDiag (F : Tests) (hcard : 0 < S.card) (hz : 0 < Z)
    (hu : 1/(2*(Z:ℝ)) ≤ ‖form P N S false F.first F.second F.third F.fourth‖) :
    (S.card:ℝ)^2 ≤ (2*(Z:ℝ)) * (∑ p ∈ S.offDiag, ‖summand P N F p‖) := by
  rw [form_eq_offDiag, norm_div, norm_pow, Complex.norm_natCast] at hu
  have hz' : (0:ℝ) < Z := by exact_mod_cast hz
  have hm : (0:ℝ) < S.card := by exact_mod_cast hcard
  have hh := (div_le_div_iff₀ (by positivity) (by positivity)).mp hu
  rw [one_mul, mul_comm] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (norm_sum_le ..) (by positivity))
/- ## The significant pairs and the branch pigeonhole -/

/-- When total weight is at least `2D`, the part below one costs at most `D`,
 even though the denominator has not been renormalized after diagonal deletion. -/
private theorem many_significant {α : Type*} (s : Finset α) (w : α → ℝ) {D A : ℕ}
    (hD : s.card ≤ D) (hmass : 2*(D:ℝ) ≤ ∑ p ∈ s, w p) (hcap : ∀ p ∈ s, w p ≤ A) :
    D ≤ (s.filter fun p => 1 ≤ w p).card * A := by
  classical
  let hi := s.filter fun p => 1 ≤ w p
  let lo := s.filter fun p => ¬ 1 ≤ w p
  have H : ∑ p ∈ hi, w p ≤ (hi.card:ℝ) * A := by
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul hi w (A:ℝ)
      (fun p hp => hcap p (mem_filter.mp hp).1)
  have L : ∑ p ∈ lo, w p ≤ (D:ℝ) := calc
    _ ≤ (lo.card:ℝ) := by
      simpa only [nsmul_eq_mul, mul_one] using sum_le_card_nsmul lo w (1:ℝ)
        (fun p hp => le_of_not_ge ((mem_filter.mp hp).2 : ¬ 1 ≤ w p))
    _ ≤ D := by exact_mod_cast ((card_filter_le ..).trans hD : lo.card ≤ D)
  have hsum : (∑ p ∈ hi, w p) + (∑ p ∈ lo, w p) = ∑ p ∈ s, w p :=
    sum_filter_add_sum_filter_not ..
  have hh : (D:ℝ) ≤ hi.card * (A:ℝ) := by linarith only [hmass,hsum,H,L]
  exact_mod_cast hh

private theorem branch_pigeonhole (s : Finset (G × G)) :
    ∃ d : Branch, s.card ≤ (s.filter fun p => branch (beta p.1 p.2) = d).card * 8 := by
  let kind (p : G × G) := branch (beta p.1 p.2)
  let A (d : Branch) := (s.filter fun p => kind p = d).card
  have hn : (univ : Finset Branch).Nonempty := ⟨⟨false,false,false⟩,mem_univ _⟩
  obtain ⟨d,_,hd⟩ := univ.exists_max_image A hn
  use d
  calc
    _ = ∑ d' : Branch, A d' := card_eq_sum_card_fiberwise (f := kind) (fun _ _ => mem_univ _)
    _ ≤ ∑ _d' : Branch, A d := sum_le_sum hd
    _ = A d * 8 := by simp [card_branch, Nat.mul_comm]

private theorem density_constant (hY : 4 ≤ Y) (hZ : 2 ≤ Z) : (36*Z)*8*2*Y^2 ≤ K Y Z := calc
  _ = 576*Z*Y^2 := by ring
  _ ≤ 10000^2*Z^2*Y^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) (Nat.le_pow (by decide)))
  _ = (10000*Y*Z)^2 := by ring
  _ ≤ K Y Z := Nat.pow_le_pow_right (by positivity) (by decide)

private theorem signal_constant (hY : 4 ≤ Y) : 4*Z ≤ K Y Z := calc
  _ ≤ 10000*Y*Z := Nat.mul_le_mul_right _ (by omega)
  _ ≤ K Y Z := Nat.le_pow (by decide)

/-- Strong form: every retained label, not just their average, carries signal
 at least `1/(4Z)` in the same four tests. -/
theorem extract_significant (hP : 2 ≤ P) (hN : N = P^32) (hS : P773KernelBounds.Shell P S)
    (hY : 4 ≤ Y) (hM : P ≤ Y * S.card) (hZ : 2 ≤ Z) (hlarge : (K Y Z)^4 ≤ P)
    (F : Tests) (hF : F.BoundedOn N) (r : Role)
    (hsig : 1/(Z:ℝ) ≤ ‖form P N S true F.first F.second F.third F.fourth‖) :
    ∃ (d : Branch) (E : Finset (ℕ × ℕ)), Family P N (K Y Z) S F r d E ∧
      ∀ i ∈ E, 1 ≤ (4*(Z:ℝ)) * ‖(d.forRole r (F.cropped N)).eval N (dir i)‖ := by
  classical
  have hp : 0 < P := by omega
  have hcard : 0 < S.card := by
    by_contra! h
    have he : S.card = 0 := by omega
    simp [he] at hM; omega
  have hqN : 16*P^2 ≤ N := calc
    _ ≤ P^4 * P^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hP 4)
    _ = P^6 := by ring
    _ ≤ N := hN ▸ Nat.pow_le_pow_right hp (by decide)
  let T (d : Branch) := d.forRole r (F.cropped N)
  have hT (d : Branch) : (T d).Slots N := d.forRole_slots r (Tests.cropped_slots hF)
  have hread (d : Branch) {p : G × G} (h : p ∈ S.offDiag) (hd : branch (beta p.1 p.2) = d) :
      ‖summand P N F p‖ = ‖(T d).eval N (dir (sorted p))‖ := by
    obtain ⟨hsize,h1,hsq,ho⟩ := prime_data hS h
    exact (mixed_ready_on d r hd hp hsize h1 hsq ho F hF).2.2.2
  let W (p : G × G) := (4*(Z:ℝ)) * ‖summand P N F p‖
  let H := S.offDiag.filter fun p => 1 ≤ W p
  have hm := mass_offDiag F hcard (show 0 < Z by omega)
    (untruncated_signal hP hN hS hY hZ hlarge F hF hsig)
  have hH : S.card^2 ≤ H.card * (36*Z) := by
    apply many_significant S.offDiag W
    · rw [offDiag_card,sq]; exact Nat.sub_le ..
    · dsimp only [W]; rw [←mul_sum, Nat.cast_pow]; linarith only [hm]
    · intro p h
      let d := branch (beta p.1 p.2)
      obtain ⟨_,hc,_,hu⟩ := sorted_geometry hS h
      have hc9 := eval_le_nine hc (hu.trans hqN) (hT d)
      calc
        W p = (4*(Z:ℝ)) * ‖(T d).eval N (dir (sorted p))‖ := by
          dsimp only [W]; rw [hread d h rfl]
        _ ≤ (4*(Z:ℝ)) * 9 := mul_le_mul_of_nonneg_left hc9 (by positivity)
        _ = (36*Z : ℕ) := by push_cast; ring
  obtain ⟨d,hd⟩ := branch_pigeonhole H
  let U := H.filter fun p => branch (beta p.1 p.2) = d
  let E := U.image sorted
  have hU : U ⊆ S.offDiag := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  have hproj : U.card ≤ E.card * 2 := card_le_twice_image hS hU
  have hdens : P^2 ≤ E.card * K Y Z := calc
    _ ≤ (Y*S.card)^2 := Nat.pow_le_pow_left hM _
    _ = S.card^2*Y^2 := by ring
    _ ≤ (H.card*(36*Z))*Y^2 := Nat.mul_le_mul_right _ hH
    _ ≤ ((U.card*8)*(36*Z))*Y^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd)
    _ ≤ (((E.card*2)*8)*(36*Z))*Y^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hproj))
    _ = E.card * ((36*Z)*8*2*Y^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (density_constant hY hZ)
  have hstrong (i) (hi : i ∈ E) : 1 ≤ (4*(Z:ℝ)) * ‖(T d).eval N (dir i)‖ := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    rw [← hread d (hU hp) (mem_filter.mp hp).2]
    exact (mem_filter.mp (mem_filter.mp hp).1).2
  have hgeom (i) (hi : i ∈ E) :
      (1 ≤ i.2 ∧ i.2 < i.1 ∧ i.1 ≤ 4*P) ∧ (dir i).Proper ∧ P^2 ≤ (dir i).q ∧ (dir i).q ≤ 16*P^2 := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    exact sorted_geometry hS (hU hp)
  refine ⟨d,E,⟨?_,fun i hi => (hgeom i hi).1,fun i hi => (hgeom i hi).2.1,
    fun i hi => (hgeom i hi).2.2,image_qfiber hS hU,hdens,hT d,?_,?_⟩,hstrong⟩
  · intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp (hU hp)
    exact ⟨p.1,ha,p.2,mem_erase.mpr ⟨hne.symm,hb⟩,(mem_filter.mp hp).2,rfl⟩
  · rw [Branch.forRole_first,Role.get_cropped]
  · have hK : 4*(Z:ℝ) ≤ K Y Z := by exact_mod_cast signal_constant (Z := Z) hY
    calc
      (E.card:ℝ) = ∑ _i ∈ E, (1:ℝ) := by simp
      _ ≤ ∑ i ∈ E, (K Y Z:ℝ) * ‖(T d).eval N (dir i)‖ := sum_le_sum fun i hi =>
        (hstrong i hi).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))
      _ = _ := (mul_sum ..).symm

/-- Finite prime-to-family adapter, starting from the actual truncated form.
 All labels occur in one D4 branch; no angular or divisor-cap hypothesis is used. -/
theorem extract (hP : 2 ≤ P) (hN : N = P^32) (hS : P773KernelBounds.Shell P S)
    (hY : 4 ≤ Y) (hM : P ≤ Y * S.card) (hZ : 2 ≤ Z) (hlarge : (K Y Z)^4 ≤ P)
    (F : Tests) (hF : F.BoundedOn N) (r : Role)
    (hsig : 1/(Z:ℝ) ≤ ‖form P N S true F.first F.second F.third F.fourth‖) :
    ∃ (d : Branch) (E : Finset (ℕ × ℕ)), Family P N (K Y Z) S F r d E := by
  obtain ⟨d,E,h,_⟩ := extract_significant hP hN hS hY hM hZ hlarge F hF r hsig
  exact ⟨d,E,h⟩

end
end PrimeFamily773
