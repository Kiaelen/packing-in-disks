# 复核记录与证明范围

日期为 2026-12-28。完整主张见 [论文](paper/main.pdf) 定理 1.1 与推论 1.2。建议先阅读第 2、4、6 节的解析论证，再分别检查第 3、5 节的有限计算。任何单独一条程序成功消息都不能代替这些论证。

## 计算机辅助部分

环境为 x86-64 Windows，Python 3.14.8，MSYS2 UCRT64 GCC 16.2.0。解压后在本目录运行 `python -I -B verify.py --all` 与 `python -I -B verify.py --all --checked`。前者以 `-O3` 编译，后者以 `-O2`、`-D_GLIBCXX_ASSERTIONS`、`-fsanitize=undefined`、`-fsanitize-undefined-trap-on-error` 和 `-fno-sanitize-recover=all` 编译。两次均从源代码开始，退出码均为 0。按行保存的[普通输出](logs/finite.txt)与[检查版输出](logs/finite-checked.txt)相同。

| 文件 | 检查的内容 | 最终记录 |
|---|---|---|
| [measure.py](checks/measure.py) | 十一圆正权证书，三个窄块和第四个内块 | 下界分子 1,000,900，预算 999,999 |
| [three.cpp](checks/three.cpp) 与 [angles.hpp](checks/angles.hpp)、[geometry.hpp](checks/geometry.hpp) | 3+7，分离轴、弧长和互补路径 | 8 个无序分配，累计测试 62,634,168 组，最终剩余 0 |
| [five.py](checks/five.py) | 附加的五圆测度证书 | 635,000 大于 628,400，单位为千分之一加权弧度 |
| [alternative.cpp](checks/alternative.cpp) | 另一套径向核算、顶点投影与整周旋转区间算法 | 全部 36 个有序分配，累计测试 140,223,402 组，最终剩余 0 |
| [regression.cpp](checks/regression.cpp) | 主程序三角表、方向与接触回归 | 200,000 个角度测试、104,671 对已分离样本双向测试、192 个接触盒 |

累计数按每层测试的三盒乘积相加，含不同层的重复覆盖，每个乘积可携带多个分配。附加三项用于交叉检查。回归程序有意绕过窄块阈值并设置人工标签，防止分离程序错误排除已知接触构型。它没有参与主证明。

| 层 | 主程序测试 | 主程序保留 | 备用程序测试 | 备用程序保留 |
|---:|---:|---:|---:|---:|
| 1 | 512 | 512 | 512 | 512 |
| 2 | 13,824 | 12,097 | 13,824 | 12,172 |
| 3 | 243,226 | 119,896 | 244,336 | 141,478 |
| 4 | 3,527,576 | 406,976 | 4,083,370 | 689,778 |
| 5 | 21,430,362 | 417,257 | 36,216,588 | 1,068,242 |
| 6 | 23,926,812 | 229,544 | 61,257,812 | 653,688 |
| 7 | 13,466,864 | 398 | 38,331,216 | 1,206 |
| 8 | 24,992 | 0 | 75,744 | 0 |

## 复查时容易忽略的细节

- 内块与窄块的定义是严格不等式。计算覆盖较大的闭集以保留边界。外块的角域依赖位置，计算对整个盒保守估计。任何被排除的父盒所含子盒也已排除。分割线上允许重复覆盖。
- 当两个中心同向时按单次圆周遍历打破平局。两个方向的间隔总和仍是整周。只有至少两个外块时才使用首尾圆弧的两项联合界。链有另一个内块时仍可忽略它来取得必要条件。
- 主程序用正弦泰勒包络和象限内的不等式求界。备用程序以反正切表、整数平方根和半平面条件确定转角区间。两者均由 Codex 编写，共用论文的几何论证。算法重写有助于查出实现差异，无法排除共同的数学错误。
- Gemini 在审阅早期备用程序时发现，支持线高度为零时，半宽虽恰为直角，区间中心极角仍有取整误差。修订版将半宽扩大至 `quarter+2*eps`，加入两项回归检查，并对 \(\pi\)、\(\pi/4\) 和测试半径平方的有理包络做整数自验。第七层保留数从 1,200 改为 1,206。两次最终运行和文稿都使用修订值。主程序没有调用该例程。
- 数学证明还依赖从装填到姿态盒的映射、链下界和等号分类。编译器、整数范围及程序与数学论证之间的对应关系都需要审阅。未定义行为检查只覆盖实际运行路径。

## Lean 4.24.0

进入 [lean](lean/) 目录。首次安装 Lean 与 mathlib 需要联网或已准备好的缓存。`lake-manifest.json` 固定依赖，mathlib 的提交为 `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`。

```sh
lake exe cache get
lake build
lake env lean -s32768 -j1 --run Audit.lean Construction
lake env lean -s32768 -j1 --run Audit.lean Geometry
```

实际测试使用已有工具链和依赖缓存。已核对 mathlib 在内的九个依赖提交，使用 Lake 的 `--packages` 本地路径覆盖和 `--no-cache` 构建一个新的项目副本。未在空机器上重新下载依赖。另用同版本 Lean 直接编译、单独回放两模块。见 [Lake 日志](logs/lean-lake.txt)及[直接编译与回放输出](logs/lean-standalone.txt)。

- [Construction.lean](lean/Construction.lean) 中的 `Ten.Packing` 对圆盘内包含和两两内部不交作全称量化。`Ten.family` 证明定理 1.1 给出的任意合法参数在标准朝向下均可行。`Ten.example_packing` 给出存在性。
- [Geometry.lean](lean/Geometry.lean) 中 `Ten.near_edges`、`Ten.far_edges` 核验了两项平方后的代数界及取等条件。`Ten.two_vertices` 处理倾斜正方形论证中给定前提下的双顶点估计。
- [Audit.lean](lean/Audit.lean) 分别读取两个模块并用同一 Lean 内核重放本地声明。Construction 的 26 项和 Geometry 的 6 项均通过，跳过 0 项。这些数字包括辅助声明。列出的五项定理各自只依赖 `propext`、`Classical.choice` 和 `Quot.sound`。
- 目前没有把 C++、Python 计算导入 Lean，也没有在 Lean 中完成任意装填的下界、取等必要性或容量定理。现有内核结果不能用作完整主定理的形式认证。

## 文件一致性

`SHA256SUMS` 按相对路径列出除清单自身以外的全部交付文件。支持 GNU coreutils 的系统可在本目录运行 `sha256sum -c SHA256SUMS`。哈希仅用于核对文件内容。
