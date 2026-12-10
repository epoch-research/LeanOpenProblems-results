import Submission.Proof.PlaceAntiBasic

/-! # Exact diameter and signed-reading counts over a field
The graph is on *distinct profiles*, not physical multiplicities. -/
namespace PlaceAnti
noncomputable section
open SecantZoom PlaceOrder PlaceEqual Finset
open scoped Classical
variable {K : Type*} [Field K] {T : Table}

def Diam (p q : Point K) := (q.1-p.1)*(q.2-p.2)=4

theorem common_diam (two : (2:K)≠0) (P : Finset (Point K)) {a b : Point K} (ne : a≠b) :
    (P.filter (fun p => Diam a p ∧ Diam b p)).card ≤ 2 := by
  let f (p : Point K) : Point K := (p.1/2,p.2/2)
  have inj : Function.Injective f := fun _ _ eq => Prod.ext ((div_left_inj' two).mp (congrArg Prod.fst eq)) ((div_left_inj' two).mp (congrArg Prod.snd eq))
  have bar {a p : Point K} (h : Diam a p) : Bar (f p) (f a) := by
    change (p.1/2-a.1/2)*(p.2/2-a.2/2)=1; rw [← sub_div,← sub_div,div_mul_div_comm,h]; field_simp [two]; ring
  obtain ⟨R,hr,ok⟩ := round_menu (inj.ne ne)
  exact (card_le_card_of_injOn f (t:=R) (fun _ hp => ok _ (bar (mem_filter.mp hp).2.1) (bar (mem_filter.mp hp).2.2)) inj.injOn).trans hr

/-- A simple bipartite graph on two copies of `P`. Squared form of the
`√3 n^(3/2)` bound; includes lists of size zero and one. -/
theorem diam_count (two : (2:K)≠0) (P : Finset (Point K)) :
    ((P ×ˢ P).filter fun t => Diam t.1 t.2).card^2 ≤ 3*P.card^3 := by
  let N p := P.filter (fun a => Diam a p)
  let r (p : Point K) (t : Point K × Point K) := Diam t.1 p ∧ Diam t.2 p
  have above (p) : P.offDiag.bipartiteAbove r p=(N p).offDiag := by ext t; simp only [mem_bipartiteAbove,mem_offDiag,N,mem_filter,r]; tauto
  have off : (∑ p ∈ P, (N p).offDiag.card) ≤ 2*P.card^2 := calc
    _ = ∑ t ∈ P.offDiag, (P.bipartiteBelow r t).card := by simpa only [above] using sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s:=P) (t:=P.offDiag) r
    _ ≤ ∑ _t ∈ P.offDiag, 2 := sum_le_sum fun t ht => common_diam two P (mem_offDiag.mp ht).2.2
    _ ≤ _ := by simp only [sum_const,smul_eq_mul,offDiag_card,sq]; rw [mul_comm 2]; exact Nat.mul_le_mul_right _ (Nat.sub_le ..)
  have count : ((P ×ˢ P).filter fun t => Diam t.1 t.2).card=∑ p ∈ P, (N p).card := by
    change _=∑ p ∈ P, (P.bipartiteBelow Diam p).card
    rw [← sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow Diam]; simp only [card_eq_sum_ones,sum_filter,sum_product,bipartiteAbove]
  have diag : (∑ p ∈ P, (N p).card) ≤ P.card^2 := by rw [sq]; exact sum_le_card_nsmul P _ _ (fun _ _ => card_filter_le ..)
  have split p : (N p).card^2=(N p).card+(N p).offDiag.card := by rw [sq,offDiag_card,Nat.add_sub_of_le (Nat.le_mul_self _)]
  rw [count]; calc
    _ ≤ P.card * ∑ p ∈ P, (N p).card^2 := sq_sum_le_card_mul_sum_sq
    _ ≤ P.card*(P.card^2+2*P.card^2) := by simp_rw [split,sum_add_distrib]; exact Nat.mul_le_mul_left _ (Nat.add_le_add diag off)
    _ = _ := by ring

/-- One signed reading, including both bars. No injectivity of pin profiles. -/
abbrev Sig (K : Type*) := Point K × K
def SignAt (p q : Point K) (o : Sig K) := Bar o.1 p ∧ Bar o.1 q ∧ o.2=o.1.1-p.1 ∧ o.1.1-q.1= -o.2

theorem SignAt.diam {p q : Point K} {o : Sig K} (e : SignAt p q o) : Diam p q := by
  obtain ⟨hp,hq,l,r⟩ := e; have h := hp.inverse; have j := hq.inverse
  rw [←l] at h; rw [r,inv_neg] at j
  have a : q.1-p.1=2*o.2 := by linear_combination -l-r
  have b : q.2-p.2=2*o.2⁻¹ := by linear_combination h-j
  rw [Diam,a,b]; field_simp [show o.2≠0 from l ▸ hp.xn]; ring

theorem SignAt.unique (two : (2:K)≠0) {p q : Point K} {o v : Sig K} (h : SignAt p q o) (j : SignAt p q v) : o=v := by
  have mid {o : Sig K} (g : SignAt p q o) : 2*o.1.1=p.1+q.1 := by linear_combination -g.2.2.1+g.2.2.2
  have x := mul_left_cancel₀ two ((mid h).trans (mid j).symm)
  exact Prod.ext (Prod.ext x (h.1.read.symm.trans ((congrArg (graph p) x).trans j.1.read))) (h.2.2.1.trans ((congrArg (·-p.1) x).trans j.2.2.1.symm))

theorem sig_count (two : (2:K)≠0) (p : ℂ → Point K) (z : ℂ → Sig K)
    (ok : ∀ h∈T.sites, SignAt (p (T.w h 0)) (p (T.w h 1)) (z h)) : (cells T z).card^2 ≤ 3*T.pins.card^3 := by
  let P := T.pins.image p
  obtain ⟨R,hs,hi,hc⟩ := representatives T.sites z
  have m := card_le_card_of_injOn (s:=R) (t:=(P ×ˢ P).filter fun t => Diam t.1 t.2) (fun h => (p (T.w h 0),p (T.w h 1)))
    (fun h hh => mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ (T.pin_mem _ (hs hh) _),mem_image_of_mem _ (T.pin_mem _ (hs hh) _)⟩,(ok h (hs hh)).diam⟩)
    (fun f hf g hg eq => hi hf hg ((ok f (hs hf)).unique two (by rw [show p (T.w f 0)=p (T.w g 0) from congrArg Prod.fst eq,show p (T.w f 1)=p (T.w g 1) from congrArg Prod.snd eq]; exact ok g (hs hg))))
  rw [cells,←hc]; exact (Nat.pow_le_pow_left m 2).trans ((diam_count two P).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left card_image_le 3)))

/-- Exact over the valued function field, not just diameter at reduction. -/
theorem exact_diameters (B : Raw K T) (two : (2:K)≠0) : (T.sites.filter (fun h => B.defect h=0)).card^2 ≤ 3*T.pins.card^3 := by
  let S := T.sites.filter fun h => B.defect h=0; have hs : S⊆T.sites := filter_subset ..
  let z h : Sig K := (B.site h,B.sp h 0)
  have u := sig_count (T:=T.restrict S hs) two B.pin z (fun h hh => ⟨B.bar h (hs hh) 0,B.bar h (hs hh) 1,rfl,by
    have eq := (mem_filter.mp hh).2; change 2*B.z h-B.pole h 0-B.pole h 1=0 at eq; change B.z h-B.pole h 1= -(B.z h-B.pole h 0); linear_combination eq⟩)
  have inj : Set.InjOn z S := fun _ hf _ hg eq => B.inj (hs hf) (hs hg) (congrArg Prod.fst eq)
  let : DecidableEq (Sig K) := Classical.decEq _
  rw [cells,card_image_of_injOn (show Set.InjOn z (T.restrict S hs).sites from inj)] at u
  exact u.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_le_card (T.used_subset hs)) _))

/-- For two actual reciprocal bars the norm-four chord condition is
precisely the exact midpoint condition. No special-fiber implication. -/
theorem chord_iff {h p q : Point K} (a : Bar h p) (b : Bar h q) : Diam p q ↔ 2*h.1-p.1-q.1=0 := by
  have y : q.2-p.2=(h.1-p.1)⁻¹-(h.1-q.1)⁻¹ := by rw [←a.inverse,←b.inverse]; ring
  have id : ((q.1-p.1)*(q.2-p.2)-4)*(h.1-p.1)*(h.1-q.1)= -(2*h.1-p.1-q.1)^2 := by rw [y]; field_simp [a.xn,b.xn]; ring
  constructor
  · intro d; unfold Diam at d; rw [d,sub_self,zero_mul,zero_mul] at id; exact eq_zero_of_pow_eq_zero (neg_eq_zero.mp id.symm)
  · intro d; rw [d,zero_pow (by decide : 2≠0),neg_zero] at id; exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp id).resolve_right b.xn)).resolve_right a.xn)

theorem exact_chords (B : Raw K T) (two : (2:K)≠0) :
    (T.sites.filter (fun h => Diam (B.pin (T.w h 0)) (B.pin (T.w h 1)))).card^2 ≤ 3*T.pins.card^3 := by
  have eq := filter_congr (s:=T.sites) (fun h hh => chord_iff (B.bar h hh 0) (B.bar h hh 1))
  exact eq.symm ▸ exact_diameters B two

/-- Convert either cubic moment bill to a uniform inhomogeneous square bill. -/
theorem cubic_bill {m n : ℕ} (c : m^2≤3*n^3) {ε : ℝ} (he : 0<ε) : (m:ℝ) ≤ ε*(n:ℝ)^2+(3/ε^2+4)^2 := by
  have h : (m:ℝ)^2≤3*(n:ℝ)^3 := by exact_mod_cast c
  rcases le_total (3/ε^2) (n:ℝ) with big|small
  · have b := (div_le_iff₀ (sq_pos_of_pos he)).mp big
    have s : (m:ℝ)^2≤(ε*(n:ℝ)^2)^2 := by nlinarith only [h,mul_le_mul_of_nonneg_right b (pow_nonneg (Nat.cast_nonneg n) 3)]
    exact (le_of_pow_le_pow_left₀ (by decide : 2≠0) (by positivity) s).trans (le_add_of_nonneg_right (sq_nonneg _))
  · by_cases b : 3≤n
    · have bn : (3:ℝ)≤n := by exact_mod_cast b
      have s : (m:ℝ)^2≤((n:ℝ)^2)^2 := by nlinarith only [h,mul_le_mul_of_nonneg_right bn (pow_nonneg (Nat.cast_nonneg n) 3)]
      have q := le_of_pow_le_pow_left₀ (by decide : 2≠0) (sq_nonneg _) s
      exact (q.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith only [small] : (n:ℝ)≤3/ε^2+4) 2)).trans (le_add_of_nonneg_left (by positivity))
    · have bn : n≤2 := by omega
      have c2 : m≤5 := by nlinarith only [c,Nat.pow_le_pow_left bn 3]
      have c3 : (m:ℝ)≤5 := by exact_mod_cast c2
      nlinarith only [c3,sq_nonneg (3/ε^2),show 0≤3/ε^2 by positivity,mul_nonneg he.le (sq_nonneg (n:ℝ))]

end
end PlaceAnti
