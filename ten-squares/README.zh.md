# Ten unit squares in a disk · 十个单位正方形的最小外接圆

2026-12-28 · 计算机辅助证明稿 · 项目维护者 Kiaelen

允许十个闭单位正方形各自任意旋转和平移，允许边界接触，内部两两不交。论文 [Ten unit squares in a disk](paper/main.pdf) 给出的最小半径是 \(R_* = 3/\sqrt 2\)，该半径的精确容量为十。若改成单位圆盘内十块可异尺寸的正方形，最大化最短边所得值为 \(\sqrt 2/3\)，取到时十块等大。

## 所有最优构型

把圆心放在原点，允许整体旋转和重新编号。各块互相平行，排成 3、4、3 三行。令 \(L=(\sqrt{17}-1)/2\)。

- 四个角的中心固定为 \((\pm1,\pm1)\)。
- 上下两行的中间块在 \((0,b_+),(0,-b_-)\)，其中 \(1\le b_\pm\le L\)。
- 中间行的中心为 \((t_i,0)\)，其中 \(-L\le t_1\)，\(t_{i+1}-t_i\ge 1\)，\(t_4\le L\)。

满足这些约束的参数全部可行。论文图 1 给出两种不同的实例。最优构型形成连续族。

## 证明如何分支

在每块正方形自身的边方向坐标系中表示其中心，选择坐标使 \(x\ge |y|\)。令 \(d^2=x^2+y^2\)。把 \(d<1\) 称为内块，把还满足 \(x<80657/100000\) 的内块称为窄块。边界 \(d=1\) 计为外块。只需排除三个或更多窄块同时出现。

1. **第四个内块。** 若已经有三个窄块，十一条圆周的正权角测度排除任何第四个内块。这个步骤涵盖 4+6、5+5 及更多内块的相应情形。`five.py` 另用五条圆周单独排除至少五个内块。
2. **3+7。** 只有三个内块时，仍需处理它们全是窄块的情形。固定三个内块的局部坐标盒，以分离轴条件推导相邻两块的有向角下界。把七个外块分到三段，每段同时利用首尾的相容性和中间圆弧的长度。对所有盒和所有分配逐级排除。计算只使用必要条件和向外取整的界，盒内的连续位置与转角均受覆盖。
3. **等号。** 余下至少八个非窄块，在半径 \(\sqrt{1+1/\sqrt2}\) 的圆周上每个至少占 \(45^\circ\)。圆周必须正好分尽。相邻端点的内外侧条件强迫四个角块，再由另外两块的分离条件得到全部取等构型。该论证也排除了更小半径。

## 如何复算

进入本目录。主程序依赖 Python 3.10 及以上版本的标准库和支持有符号 128 位整数的 C++17 编译器。使用默认的 `g++` 或通过 `--cxx` 指定编译器。运行有限计算无需联网。

```sh
python -I -B verify.py
python -I -B verify.py --all
python -I -B verify.py --all --checked
```

第一条覆盖论文的两项必要计算。第二条另跑 5+5 证书、不同算法的复算和回归测试。第三条在 GCC 上加用未定义行为陷阱和标准库断言。每次均从源码编译，在临时目录生成可执行文件。成功时退出码为 0，末行是 `PASS requested finite checks`。主程序的正确性还依赖论文中的几何推导和覆盖论证。

[复核记录](VERIFICATION.md) 列出输入、输出、Lean 编译方式与形式化范围。[既有工作](PRIOR.md) 说明与 Friedman、Vu-Le、Sadaka 等人的关系。论文使用 `amsart`，图与参考文献已嵌入 [main.tex](paper/main.tex)。在 `paper` 内用 `pdflatex -no-shell-escape -halt-on-error main.tex` 编译三次即可。

## 状态与贡献

OpenAI Codex agents 完成证明、两套复算程序、部分 Lean 形式化与论文。Gemini 独立审阅初始札记，编写探索性角度筛查程序，审查主程序、等号论证与稿件，并在备用程序中发现一处已修正的舍入问题。两套算法共享数学框架。审查来自 AI 协作，尚未经过外部同行评审。

Lean 4.24.0 目前核验了给定参数的整族构型可行，以及若干几何代数引理。最小半径下界、全部取等构型的必要性与容量推论仍以论文和有限计算为依据。此版本通过 GitHub 公开供复核，未声明优先权。

For English readers, start with [the paper](paper/main.pdf) and run `python -I -B verify.py --all`. Only `checks/measure.py` and `checks/three.cpp` with its two headers are needed for the finite parts of the proof. The Lean files cover the construction and selected auxiliary inequalities. The full theorem has not been formalized.
