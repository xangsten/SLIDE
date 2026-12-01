# Слайдинг при обобщённой гладкости

- [Постановка задачи](<исследовательская задача.md>) описывает цель исследования и исходные статьи.
- [Статьи и переводы](papers/) собраны в отдельной папке.
- [Research](research/) — эксперименты, гипотезы, варианты алгоритмов и рабочие планы.
- [Results](results/) — [отчёт о прямой адаптации](results/report/report.pdf) ([LaTeX](results/report/report.tex)) и [статья о локализованном слайдинге](results/article/article.pdf) ([LaTeX](results/article/article.tex)).
- [Archive](archive/) — прежние версии отчёта и снятые с текущего рассмотрения материалы.

## Сборка документов

Оба документа используют [общую преамбулу](results/preamble.tex) и собираются XeLaTeX из своих каталогов.

```sh
(cd results/article && latexmk -xelatex article.tex)
(cd results/report && latexmk -xelatex report.tex)
```

## Формализация в Lean

Из каталога LeanLab команда `lake build` собирает весь проект, а `lake build LeanLab.PathA` проверяет путь А и его общие зависимости. [Точка входа проекта](LeanLab/LeanLab.lean)

- **PathA.** Расписание циклов, адаптивная рекурсия, зазор принятого прохода и итоговая теорема `Family.pathA_of_symmetric`. [Schedule](LeanLab/LeanLab/PathA/Schedule.lean) · [Pass](LeanLab/LeanLab/PathA/Pass.lean) · [Guarantees](LeanLab/LeanLab/PathA/Guarantees.lean) · [Restart](LeanLab/LeanLab/PathA/Restart.lean)
- **Common.** Симметричная гладкость, проекции, усреднение и общие леммы рекурсии. [Общие модули](LeanLab/LeanLab/Common/)
- **Variants.** Двухуровневый поиск, неускоренная и ускоренная схемы, рекурсия с фиксированной кривизной и многоуровневые динамические веса. [Остальные схемы](LeanLab/LeanLab/Variants/)

## GitHub configuration for LeanLab

To set up your new GitHub repository, follow these steps:

* Under your repository name, click **Settings**.
* In the **Actions** section of the sidebar, click "General".
* Check the box **Allow GitHub Actions to create and approve pull requests**.
* Click the **Pages** section of the settings sidebar.
* In the **Source** dropdown menu, select "GitHub Actions".

