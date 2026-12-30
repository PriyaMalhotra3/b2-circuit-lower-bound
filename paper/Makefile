# Copyright 2026 Google LLC
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

OUT ?= build
PDFLATEX ?= pdflatex
FLAGS := -interaction=nonstopmode -halt-on-error -output-directory="$(OUT)"

.PHONY: all clean
all: $(OUT)/main.pdf

.DELETE_ON_ERROR:
$(OUT)/main.pdf: main.tex Makefile
	mkdir -p "$(OUT)"
	$(PDFLATEX) $(FLAGS) main.tex
	$(PDFLATEX) $(FLAGS) main.tex
	$(PDFLATEX) $(FLAGS) main.tex

clean:
	rm -f "$(OUT)/main.aux" "$(OUT)/main.log" "$(OUT)/main.out" \
	      "$(OUT)/main.toc" "$(OUT)/main.pdf"
