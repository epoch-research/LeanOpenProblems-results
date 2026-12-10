import Submission.Frame
import Submission.BuildMeet

/-! Existence of the two-root block and the chain of seven frames. The data
below are integer enclosures on the grid of mesh `10⁻⁶⁴`. A parameter window
selects the intended intersection of each pair of circles. The centers of the
boxes other than the three initial singleton points are *not* used as exact
vertex coordinates. -/

namespace Polygon97
open FrameBuild

noncomputable section
namespace FrameBuild

private def grid : ℤ := 10^64
private theorem grid_pos : 0 < grid := by decide

private def box (x y e : ℤ) : Vec Ball := (⟨x,e⟩, ⟨y,e⟩)

private def gBox : Fin 8 → Vec Ball := ![
  box grid 0 0,
  box 10011263638872345691933163142739035360648763527762133348306254556 (-11289084509921009810528292462537988169039807359678780742658353) 0,
  box 9992015951246335651996201869883823316604995887526328295537064045 7967104135037914408356492169860924556094317722232917157357040 10000,
  box 10007958631825724697610635673196703045136639420346513523504567582 (-7975576444351131206077311143018803975549215097952310810146497) 10000,
  box 9999995763841754390346197727451388335915895830392149448161776263 4236153460274647213121799234698251601875047862745155785059 10,
  box 10003293079693439490056110653031579416275277539760329421733367354 (-3299492220738735760221215034129844620742437419729372153577378) 10000,
  box 10019208695059226259292873766300235555979686968569088179455119346 (-19287139495433409933266239632828774171454904022905142612181720) 10000,
  box 10011259407520575411852888623459555943766922362596754745190491212 (-11284834012446395336624629085210734584833463881873044531456799) 10]

private def qBox : Fin 7 → Vec Ball := ![
  box 9999923706345724694348547559556733868660474165061321024623776917 22552658858653675746528385101146481320763096503866559386715321 0,
  box 9782379569008481470870072895861504575562569210100089099787169093 226731786360984630741690925982562608537856397789452131322595191 10000000,
  box 9523865402541213489753365889465974258728311171258390449820118555 449124482735173537557700325512165068132841257763336706455658230 10000000000,
  box 9434857154549355904303654253384318622083650694791753810214833149 521962043847740721279015682891683285407587541202631927845099256 10000000000000,
  box 9328038381086211153123015677843849400711914500973958468330336596 606516227683867168296463660649340786783251814738275596123435634 10000000000000000,
  box 9259663943320247250918720720548087803955575650042659341935575114 659232079033077197640043433307034807367151776628475946717043368 10000000000000000000,
  box 9118974197851096025309126559796573735432635423651970839838310716 763788035130968849881727286716208723678723170070135787146407705 10000000000000000000000]

private def gWin : Fin 6 → Ball := ![
  ⟨5314231362177534774696308930862394486860767383925040851525385, 1000⟩,
  ⟨-5314231362177534774696308930862394486860767383925040851525385, 1000⟩,
  ⟨2824103104406274954245377674768717662960867576056393138341, 1⟩,
  ⟨5317228480098877566441800983632769139419427447883627594498313, 1000⟩,
  ⟨-5317228480098877566441800983632769139419427447883627594498313, 1000⟩,
  ⟨2827289472886376906191261353976231380380236170877848274383, 1⟩]

private def qWin : Fin 6 → Ball := ![
  ⟨138440489112047378855291992501617878676699252221248571651640909, 1000000⟩,
  ⟨158005945137398535369655473690059053816796799897076402914364453, 1000000000⟩,
  ⟨53861573340909707111202884139852786958623871743178561328692626, 1000000000000⟩,
  ⟨63754217915771616742316956401060239140499536460317034089288091, 1000000000000000⟩,
  ⟨40507315819093913696374928625000686625866592166775867412668279, 1000000000000000000⟩,
  ⟨81940673848855016777986213583070325675870475884480661853500889, 1000000000000000000000⟩]

/-- These decisions use kernel reduction on polynomials in integer boxes. -/
private theorem leavesChecked (l : Fin 6) :
    leafCheck grid (l.val % 3 == 2) (gBox (parent l)) (gBox (other l)) (gWin l)
      (gBox (leafIdx l)) := by
  fin_cases l <;> decide +kernel

private theorem bracesChecked (t : Fin 6) :
    braceCheck grid (qBox t.castSucc) (qBox 0) (gBox (leafIdx (word t))) (qWin t)
      (qBox t.succ) := by
  fin_cases t <;> decide +kernel

private theorem gNear (i : Fin 8) (p : Cell (gBox i)) : Near (p.pt grid) (gCode i) := by
  apply code_near _ grid_pos
  fin_cases i <;> decide +kernel

private theorem qNear (j : Fin 7) (p : Cell (qBox j)) : Near (p.pt grid) (qCode j) := by
  apply code_near _ grid_pos
  fin_cases j <;> decide +kernel

end FrameBuild

theorem frameExists : ∃ (g : Fin 8 → Pt) (q : Fin 7 → Pt), Exact g q ∧
    (∀ i, Near (g i) (gCode i)) ∧ (∀ j, Near (q j) (qCode j)) := by
  let g0 : Cell (gBox 0) := Cell.int grid 0
  let g1 : Cell (gBox 1) := Cell.int (gBox 1).1.mid (gBox 1).2.mid
  let q0 : Cell (qBox 0) := Cell.int (qBox 0).1.mid (qBox 0).2.mid
  obtain ⟨g2, hl0, hr0⟩ := leafStep grid grid_pos false g0 g1
    (gWin 0) (gBox 2) (leavesChecked 0)
  obtain ⟨g3, hl1, hr1⟩ := leafStep grid grid_pos false g0 g1
    (gWin 1) (gBox 3) (leavesChecked 1)
  obtain ⟨g4, hl2, hr2⟩ := leafStep grid grid_pos true g0 g1
    (gWin 2) (gBox 4) (leavesChecked 2)
  obtain ⟨g5, hl3, hr3⟩ := leafStep grid grid_pos false g1 g0
    (gWin 3) (gBox 5) (leavesChecked 3)
  obtain ⟨g6, hl4, hr4⟩ := leafStep grid grid_pos false g1 g0
    (gWin 4) (gBox 6) (leavesChecked 4)
  obtain ⟨g7, hl5, hr5⟩ := leafStep grid grid_pos true g1 g0
    (gWin 5) (gBox 7) (leavesChecked 5)
  obtain ⟨q1, hp0, hb0⟩ := braceStep grid grid_pos q0 q0 g6
    (qWin 0) (qBox 1) (bracesChecked 0)
  obtain ⟨q2, hp1, hb1⟩ := braceStep grid grid_pos q1 q0 g7
    (qWin 1) (qBox 2) (bracesChecked 1)
  obtain ⟨q3, hp2, hb2⟩ := braceStep grid grid_pos q2 q0 g3
    (qWin 2) (qBox 3) (bracesChecked 2)
  obtain ⟨q4, hp3, hb3⟩ := braceStep grid grid_pos q3 q0 g5
    (qWin 3) (qBox 4) (bracesChecked 3)
  obtain ⟨q5, hp4, hb4⟩ := braceStep grid grid_pos q4 q0 g4
    (qWin 4) (qBox 5) (bracesChecked 4)
  obtain ⟨q6, hp5, hb5⟩ := braceStep grid grid_pos q5 q0 g2
    (qWin 5) (qBox 6) (bracesChecked 5)
  let g : Fin 8 → Pt := ![g0.pt grid, g1.pt grid, g2.pt grid, g3.pt grid,
    g4.pt grid, g5.pt grid, g6.pt grid, g7.pt grid]
  let q : Fin 7 → Pt := ![q0.pt grid, q1.pt grid, q2.pt grid, q3.pt grid,
    q4.pt grid, q5.pt grid, q6.pt grid]
  refine ⟨g, q, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · change ((grid:ℝ)/(grid:ℝ), ((0:ℤ):ℝ)/(grid:ℝ)) = (1,0)
    norm_num [grid]
  · intro l
    fin_cases l
    · exact hl0
    · exact hl1
    · exact hl2
    · exact hl3
    · exact hl4
    · exact hl5
  · intro l
    fin_cases l
    · exact hr0
    · exact hr1
    · exact hr2
    · exact hr3
    · exact hr4
    · exact hr5
  · intro t
    fin_cases t
    · exact hp0
    · exact hp1
    · exact hp2
    · exact hp3
    · exact hp4
    · exact hp5
  · intro t
    fin_cases t
    · exact hb0
    · exact hb1
    · exact hb2
    · exact hb3
    · exact hb4
    · exact hb5
  · intro i
    fin_cases i
    · exact gNear 0 g0
    · exact gNear 1 g1
    · exact gNear 2 g2
    · exact gNear 3 g3
    · exact gNear 4 g4
    · exact gNear 5 g5
    · exact gNear 6 g6
    · exact gNear 7 g7
  · intro j
    fin_cases j
    · exact qNear 0 q0
    · exact qNear 1 q1
    · exact qNear 2 q2
    · exact qNear 3 q3
    · exact qNear 4 q4
    · exact qNear 5 q5
    · exact qNear 6 q6

end
end Polygon97
