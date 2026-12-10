import Submission.Proof.PlaceOrderChart
/-! # Prescribed scale, arbitrary extreme orders and arbitrary residue multiplicities -/
namespace PlaceOrder
noncomputable section
open SecantZoom Finset
open scoped Classical
universe u
variable {K k : Type*} [Field K] [Field k] {T : Table}

theorem round_menu {p q : Point k} (ne : p ≠ q) : ∃ R : Finset (Point k), R.card≤2 ∧ ∀ o, Bar o p → Bar o q → o∈R := by
  by_cases eq : p.2=q.2
  · refine ⟨∅,by simp,fun o hp hq => False.elim (ne (Prod.ext ?_ eq))⟩
    have e := hp.inverse.symm.trans (eq.symm ▸ hq.inverse)
    exact sub_right_inj.mp (inv_injective e)
  · obtain ⟨R,b,h⟩ := probe_menu p q eq; exact ⟨R,b,fun o hp hq => (h o).mpr ⟨hp,hq⟩⟩

def Fst (C : Clock K) (B : Bars (K:=K) T) (t : Bool) (p : ℂ) : Profile C.k := ⟨t,if t then rd C (B.pin p).1 else 0,rd C (B.pin p).2⟩
def Snd (C : Clock K) (B : Bars (K:=K) T) (p : ℂ) : Profile C.k := Fst C B true p

theorem Level.reads {B : Bars (K:=K) T} {C : Clock K} {t} (H : Level B C t 0) : Reads T (Fst C B t) (Snd C B) (fun p => rd C (B.pin p).1) (point C ∘ B.site) := by
  intro h hh; refine ⟨?_,read_round C (B.bar h hh 1) (H.mid h hh),rd_close C (H.high h hh)⟩
  cases t
  · simpa [Fst,Profile.On,point] using read_flat C (B.bar h hh 0) (H.low h hh)
  · exact read_round C (B.bar h hh 0) (H.low h hh)

theorem Level.unlike {B : Bars (K:=K) T} {C : Clock K} {t} (H : Level B C t 0) (h) (hh : h ∈ T.sites) : Fst C B t (T.w h 0) ≠ Snd C B (T.w h 1) := by
  cases t
  · simp [Fst,Snd]
  · intro e; exact (tangent_different C (B.bar h hh 0).xn (B.bar h hh 1).xn (H.low h hh) (H.mid h hh) (H.trans rfl h hh)).2 (congrArg Profile.a e)

theorem Level.box_exposure {T : Table} {t : Bool} {B : Bars (K:=K) T} {C : Clock K} (H : Level B C t 0)
    (apart : ∀ f ∈ T.sites, ∀ g ∈ T.sites, Fst C B t (T.w f 0) ≠ Snd C B (T.w g 1)) :
  let z := point C ∘ B.site
  Exposure T z 0 1 (if t then 2 else 1) ∧ Exposure T z 0 2 1 ∧ Exposure T z 1 2 1 := by
  let z := point C ∘ B.site; let p := point C ∘ B.pin
  have a (h) (hh : h∈T.sites) : if t then Bar (z h) (p (T.w h 0)) else (z h).2=(p (T.w h 0)).2 := by
    cases t
    · exact read_flat C (B.bar h hh 0) (H.low h hh)
    · exact read_round C (B.bar h hh 0) (H.low h hh)
  have b (h) (hh : h∈T.sites) : Bar (z h) (p (T.w h 1)) := H.reads h hh |>.2.1
  have c (h) (hh : h∈T.sites) : (z h).1=(p (T.w h 2)).1 := (H.reads h hh).2.2
  refine ⟨expose_by T z ?_,expose_by T z ?_,expose_by T z ?_⟩
  · intro i j; cases t
    · refine ⟨{(back (p j) (p i).2,(p i).2)},by simp,fun f hf g hg ei ej eq => ?_⟩
      have af : (z f).2=(p i).2 := ei ▸ a f hf; have bg : Bar (z f) (p j) := eq ▸ ej ▸ b g hg
      exact mem_singleton.mpr (Prod.ext (by rw [← af]; exact bg.swap.read.symm) af)
    · by_cases ne : p i ≠ p j
      · obtain ⟨R,cost,ok⟩ := round_menu ne; exact ⟨R,cost,fun f hf g hg ei ej eq => ok _ (ei ▸ a f hf) (eq ▸ ej ▸ b g hg)⟩
      · refine ⟨∅,by simp,fun f hf g hg ei ej _ => False.elim (apart f hf g hg ?_)⟩
        rw [ei,ej]; have e := not_ne_iff.mp ne; exact congrArg (fun v : Point C.k => (⟨true,v.1,v.2⟩ : Profile C.k)) e
  · intro i j; let x := (p j).1
    refine ⟨{(x,if t then graph (p i) x else (p i).2)},by simp,fun f hf g hg ei ej eq => mem_singleton.mpr (Prod.ext ?_ ?_)⟩
    · exact (congrArg Prod.fst eq).trans ((c g hg).trans (congrArg (fun j => (p j).1) ej))
    · have ex : (z f).1=x := (congrArg Prod.fst eq).trans ((c g hg).trans (congrArg (fun j => (p j).1) ej))
      cases t
      · exact ei ▸ a f hf
      · have bar : Bar (z f) (p i) := ei ▸ a f hf; exact ex ▸ bar.read.symm
  · intro i j; refine ⟨{((p j).1,graph (p i) (p j).1)},by simp,fun f hf g hg ei ej eq => ?_⟩
    have ex : (z f).1=(p j).1 := (congrArg Prod.fst eq).trans ((c g hg).trans (congrArg (fun j => (p j).1) ej))
    have bar : Bar (z f) (p i) := ei ▸ b f hf; exact mem_singleton.mpr (Prod.ext ex (ex ▸ bar.read.symm))

/-- The class is existential over places, scales and mode. There is no common
field for a sequence of tables. -/
def Prescribed (T : Table) := ∃ (K : Type u) (_ : Field K) (C : Clock K) (_ : CharZero C.k) (B : Bars (K:=K) T) (t : Bool) (r : ℤ), Level B C t r

theorem prescribed (chart : Chart) : Law Prescribed.{u} := by
  intro ε he; let e := ε/16; have ep : 0<e := by dsimp [e]; positivity
  obtain ⟨t₀,ht,cap⟩ := exact_relative.{u,u} chart.affine e ep
  let η := ε/(16*(t₀+1)); have hp : 0<η := by dsimp [η]; positivity
  obtain ⟨K₀,hK,occ⟩ := occupied.{u} chart hp
  refine ⟨8*t₀*K₀,by positivity,fun T ⟨K,inst,C,cz,B,t,r,H⟩ => ?_⟩
  let B₀ := B.zoom C r; have H₀ := H.zero
  obtain ⟨R,hr,hm,apart⟩ := separate T.sites (fun h => Fst C B₀ t (T.w h 0)) (fun h => Snd C B₀ (T.w h 1)) H₀.unlike
  let T' := T.restrict R hr; let B' := B₀.cut R hr; let H' := H₀.cut R hr
  let z := point C ∘ B'.site
  have ex := H'.box_exposure apart
  have ch u (hu : u ∈ cells T' z) : ((fiber T' z u).card:ℝ) ≤ e*(lists T' (fiber T' z u)).W+2*t₀ := by
    let S := fiber T' z u; let hs : S ⊆ T'.sites := fiber_sub T' z u
    have cert := (H'.cut S hs).child u.1 (fun h hh => congrArg Prod.fst (fiber_eq (T:=T') (z:=z) hh))
    by_cases big : t₀≤(lists T' S).W
    · exact (cap cert big).trans (le_add_of_nonneg_right (by positivity))
    · have h := marks_le T' hs; change (S.card:ℝ) ≤ _; linarith only [h,not_le.mp big,mul_nonneg ep.le (lists T' S).W_nonneg]
  have bill := cell_count T' z ep.le (ex.1.mono (b:=2) (by split <;> decide)) (ex.2.1.mono (by decide)) (ex.2.2.mono (by decide)) ch
  have co := occ T' _ _ _ z H'.reads
  have n : size T' ≤ size T := Nat.cast_le.mpr (card_le_card (T.used_subset hr))
  have sm : mass T ≤ 4*mass T' := by exact_mod_cast hm
  have ηeq : η*(16*(t₀+1))=ε := div_mul_cancel₀ _ (by positivity)
  have le : (8*e+8*t₀*η) ≤ ε := by dsimp [e]; linarith only [ηeq,hp]
  norm_num at bill
  nlinarith only [sm,bill,mul_le_mul_of_nonneg_left co (show 0≤2*t₀ by positivity),mul_le_mul_of_nonneg_right le (sq_nonneg (size T')),mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) n 2) he.le]
end
end PlaceOrder
